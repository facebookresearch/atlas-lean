/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.CollegeManipulation.Basic
public import Mathlib.Data.Finset.Image

/-!
# Pre-arranged matches

In a college-admissions market with responsive preferences (`ResponsiveMarket`), a college and a
student may arrange a match before the mechanism runs: the student leaves the market, and the
college takes part with one position fewer. The pair manipulates via pre-arrangement when both
gain weakly and one strictly, and the college can manipulate via pre-arrangement when it gains
strictly with some student who gains weakly.

## Main definitions

* `ResponsiveMarket.preArrangement`: the set of students a college gets with a pre-arranged
  match, and the two notions of manipulation via pre-arrangement.

## Implementation notes

The market without the student `s` has the students `{t // t ≠ s}`, their lists, and the colleges'
lists restricted to them (`listWithout`). A mechanism for it is given for each student, as
`φ' s`, next to the mechanism `φ` for the whole market: `Mechanism` fixes the type of students.
`ResponsiveMarket.preArrangement` returns its notions together, as the fields of
`PreArrangementNotions`, so that one declaration states them.

## References

* [F. Kojima and P. A. Pathak, *Online appendix to "Incentives and stability in large two-sided
  matching markets"* (Section A.1)][kojima2009incentivesappendix]
* [T. Sönmez, *Can pre-arranged matches be avoided in two-sided matching markets?* (Section 3;
  not read)][sonmez1999prearranged]
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.CollegeAdmissions

open MathlibExt.Order RuralHospitals

variable {S C : Type*}

-- A college's list restricted to the students other than `s`: two options are ranked as their
-- images in `Option S`.
@[nolint docBlame]
def listWithout (P : StrictTotalOrder (Option S)) (s : S) :
    StrictTotalOrder (Option {t // t ≠ s}) where
  lt x y := P.lt (x.map Subtype.val) (y.map Subtype.val)
  irrefl _ := P.irrefl _
  trans h k := P.trans h k
  total hne := P.total fun h => hne (Option.map_injective Subtype.val_injective h)

-- The notions that `ResponsiveMarket.preArrangement` gives, for the quotas `q`: the set a college
-- gets when it pre-arranges a match with a student, which is that student alone when the
-- college's quota is one, and the two notions of manipulation via pre-arrangement.
@[nolint docBlame]
structure PreArrangementNotions (S C : Type*) (q : C → ℕ) where
  preArrangedSet : C → S → Finset S
  preArrangedSet_of_quota_eq_one : ∀ c s, q c = 1 → preArrangedSet c s = {s}
  PairManipulates : C → S → Prop
  CanManipulate : C → Prop

attribute [nolint docBlame] PreArrangementNotions.preArrangedSet
  PreArrangementNotions.preArrangedSet_of_quota_eq_one PreArrangementNotions.PairManipulates
  PreArrangementNotions.CanManipulate

namespace ResponsiveMarket

variable [Fintype S] [DecidableEq S] [DecidableEq C]

-- The set of students `c` gets when it pre-arranges a match with `s`: `s`, and the students `φ' s`
-- assigns `c` in the market without `s`, where `c` has one position fewer.
@[nolint docBlame]
noncomputable def preArrangedSet (M : ResponsiveMarket S C)
    (φ' : (s : S) → (q : C → ℕ) → MPrefsSingle {t // t ≠ s} C → WPrefsSingle {t // t ≠ s} C →
      Assignment {t // t ≠ s} C q) (c : C) (s : S) : Finset S :=
  insert s ((roster (φ' s (Function.update M.quota c (M.quota c - 1))
    (fun t => M.studentPrefs t.1) (fun c' => listWithout (M.collegePrefs c') s)).assign c).map
      (Function.Embedding.subtype _))

/-- **Pre-arranged matches.** Let `M` be a college-admissions market with responsive preferences,
with true lists and quotas $(P, q)$. Let `φ` be a mechanism for its students and, for each student
`s`, `φ' s` a mechanism for the market without `s`, each mapping every reported profile of quotas,
students' lists and colleges' lists to a matching for those quotas. A college `c` and a student
`s` may pre-arrange a match before the mechanism runs. Then `s` leaves the market, and `c` takes
part with one position fewer,

$$
X_{c,s} = \varphi'_s(P_{-s}, (q_c - 1, q_{-c}))(c) \cup \{s\},
$$

where $P_{-s}$ consists of the other students' lists and the colleges' lists restricted to the
other students. When $q_c = 1$, $X_{c,s} = \{s\}$. Let $\mu = \varphi(P, q)$, let colleges compare
sets of students by their orders on sets (`setPrefs`), and let $R_s$ be the weak form of `s`'s
list.

* The pair $(c, s)$ *manipulates via pre-arrangement* (`PairManipulates c s`) if both gain weakly
  and at least one strictly: $X_{c,s} \succeq_c \mu(c)$ and $c \mathrel{R_s} \mu(s)$, and one of
  the two holds strictly.
* College `c` *can manipulate via pre-arrangement* (`CanManipulate c`) if
  $X_{c,s} \succ_c \mu(c)$ for some student `s` with $c \mathrel{R_s} \mu(s)$.

Here the market without `s` has the students other than `s`, and `X_{c,s}` is
`preArrangedSet M φ' c s`.

Source's version: Kojima and Pathak define the second notion, for the student-optimal stable
mechanism, and credit the idea to Sönmez; the first follows Sönmez's definition, which allows a
college left with no position. Here `φ` and the `φ' s` are any mechanisms.

Source: [F. Kojima and P. A. Pathak, *Online appendix to "Incentives and stability in large
two-sided matching markets"* (Section A.1)][kojima2009incentivesappendix]; [T. Sönmez, *Can
pre-arranged matches be avoided in two-sided matching markets?* (Section 3; not
read)][sonmez1999prearranged]. -/
noncomputable def preArrangement (M : ResponsiveMarket S C)
    (φ : (q : C → ℕ) → MPrefsSingle S C → WPrefsSingle S C → Assignment S C q)
    (φ' : (s : S) → (q : C → ℕ) → MPrefsSingle {t // t ≠ s} C → WPrefsSingle {t // t ≠ s} C →
      Assignment {t // t ≠ s} C q) :
    PreArrangementNotions S C M.quota where
  preArrangedSet := M.preArrangedSet φ'
  preArrangedSet_of_quota_eq_one c s h := by
    rw [preArrangedSet, roster_eq_empty_of_quota_zero _ (by simp [h])]
    simp
  PairManipulates c s :=
    (M.preArrangedSet φ' c s = roster (φ M.quota M.studentPrefs M.collegePrefs).assign c ∨
        (M.setPrefs c).lt (M.preArrangedSet φ' c s)
          (roster (φ M.quota M.studentPrefs M.collegePrefs).assign c)) ∧
      (some c = (φ M.quota M.studentPrefs M.collegePrefs).assign s ∨
        (M.studentPrefs s).lt (some c) ((φ M.quota M.studentPrefs M.collegePrefs).assign s)) ∧
      ((M.setPrefs c).lt (M.preArrangedSet φ' c s)
          (roster (φ M.quota M.studentPrefs M.collegePrefs).assign c) ∨
        (M.studentPrefs s).lt (some c) ((φ M.quota M.studentPrefs M.collegePrefs).assign s))
  CanManipulate c := ∃ s,
    (M.setPrefs c).lt (M.preArrangedSet φ' c s)
        (roster (φ M.quota M.studentPrefs M.collegePrefs).assign c) ∧
      (some c = (φ M.quota M.studentPrefs M.collegePrefs).assign s ∨
        (M.studentPrefs s).lt (some c) ((φ M.quota M.studentPrefs M.collegePrefs).assign s))

end ResponsiveMarket

end MathlibExt.GameTheory.Matching.CollegeAdmissions
