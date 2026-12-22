/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Pumping

/-! # Pumping down undelimited binary copies -/

@[expose] public section

namespace BinaryCopyWindow

/-- **Four homogeneous runs giving two undelimited copies.**
At scale $p$ concatenate $p$ zeros, $p$ ones, $p$ zeros and $p$ ones. The midpoint is just a
change of bit, not an extra marker or an extra alphabet symbol. For $p=0$ this word is empty.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.8.2, second example, pp. 130–131, uses this four-run square as the
successful witness in the context-free pumping argument. -/
def witness (p : ℕ) : List Bool :=
  let h := List.replicate p false ++ List.replicate p true
  h ++ h

private theorem lookup (p i : ℕ) : (witness p)[i]? =
    if i < p then some false else if i < 2*p then some true else if i < 3*p then some false
    else if i < 4*p then some true else none := by
  simp only [witness,List.append_assoc,List.getElem?_append,List.length_replicate,
    List.getElem?_replicate]
  split_ifs <;> first | rfl | omega

/-- **Every legal short two-factor deletion breaks the four-run square.**
Let $p>0$. Split the witness as $uvxyz$, with a nonempty concatenation $vy$ and at most $p$
letters in the window $vxy$. After deleting $v$ and $y$, the word $uxz$ cannot consist of two
identical halves. The deleted factors need not both be nonempty and the retained gap $x$ may
cross the original midpoint. No distinguished separator is used.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.8.2, second example, pp. 130–131, splits the pump window into the left,
right, and middle-crossing cases. We give explicit unequal positions at the putative new
half-length offset, using only the zero pumping exponent. -/
theorem deletion_breaks (p : ℕ) (hp : 0 < p) (u v x y z : List Bool)
    (hs : witness p = u ++ v ++ x ++ y ++ z) (hne : v ++ y ≠ [])
    (hwin : (v ++ x ++ y).length ≤ p) :
    ¬∃ t : List Bool, u ++ x ++ z = t ++ t := by
  rintro ⟨t,ht⟩
  let d := v.length + y.length
  let k := t.length
  let w := u++x++z
  have h₀ := congrArg List.length hs
  have h₁ := congrArg List.length ht
  have hd := List.length_pos_iff.mpr hne
  simp only [witness,List.length_append,List.length_replicate] at h₀ h₁ hd hwin
  have hk : p ≤ k ∧ k < 2*p ∧ 2*k+d = 4*p := by dsimp [k,d]; omega
  have pre (j : ℕ) (hj : j < u.length) : w[j]? = (witness p)[j]? := by
    rw [hs]
    simp only [w,List.append_assoc]
    rw [List.getElem?_append_left hj,List.getElem?_append_left hj]
  have post (j : ℕ) (hj : u.length+x.length ≤ j) : w[j]? = (witness p)[j+d]? := by
    rw [hs]
    have hj' : (u++v++x++y).length ≤ j+d := by simp only [List.length_append]; dsimp [d]; omega
    dsimp only [w]
    rw [List.getElem?_append_right (by simpa using hj),List.getElem?_append_right hj']
    simp only [List.length_append]; congr 1; dsimp [d]; omega
  have periodic (j : ℕ) (hj : j < k) : w[j]? = w[j+k]? := by
    change (u++x++z)[j]? = (u++x++z)[j+k]?
    rw [ht,List.getElem?_append_left hj,List.getElem?_append_right (by dsimp [k]; omega)]
    simp [k]
  by_cases left : u.length + v.length + x.length + y.length ≤ 2*p
  · let j := 2*p-d
    have ha : u.length+x.length ≤ j := by dsimp [j,d]; omega
    have hj : j < k := by dsimp [j]; dsimp [d] at *; omega
    have eq := periodic j hj
    rw [post j ha,post (j+k) (by omega),lookup,lookup] at eq
    dsimp [j] at eq
    split_ifs at eq <;> first | contradiction | omega
  by_cases right : 2*p ≤ u.length
  · have eq := periodic 0 (lt_of_lt_of_le hp hk.1)
    rw [pre 0 (by omega),pre (0+k) (by omega),lookup,lookup] at eq
    split_ifs at eq <;> first | contradiction | omega
  · have eq := periodic (p-1) (by omega)
    have hp' : p-1 < u.length := by omega
    have hq : u.length+x.length ≤ p-1+k := by dsimp [d] at hk; omega
    rw [pre _ hp',post _ hq,lookup,lookup] at eq
    split_ifs at eq <;> first | contradiction | omega

/-- **The binary copy language without a separator is not context-free.**
No context-free grammar over bits generates exactly the words $tt$ with $t$ an arbitrary
binary word. In particular $t$ is not required to have any run structure. The proof selects
a square with four long runs at the hypothetical pumping length and deletes both pumped
factors. It uses neither closure under complement nor a fresh separator symbol.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §3.8.2, second example, pp. 129–131, proves failure of context-freeness for
undelimited copying on two letters. Here the finite alphabet is represented by Booleans. -/
theorem not_context_free :
    ¬Language.IsContextFree ({w | ∃ t : List Bool, w = t++t} : Language Bool) := by
  intro h
  obtain ⟨p,hp,hpump⟩ := Cslib.Language.IsContextFree.pumping h
  have hw : ∃ t : List Bool, witness p = t++t := ⟨_,rfl⟩
  obtain ⟨u,v,x,y,z,hs,hn,hl,hi⟩ := hpump (witness p) hw (by simp [witness])
  have he := hi 0
  change ∃ t : List Bool, _ = t++t at he
  exact deletion_breaks p hp u v x y z hs hn hl (by simpa using he)

end BinaryCopyWindow
