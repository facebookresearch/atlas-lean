/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree

/-!
# Reachability by generalized Cohn steps

Every generalized Markov triple with largest middle entry has a Cohn lift reached from
an associated triple over $(1,1,1)$. Both Cohn steps induce the corresponding Vieta jumping
on upper-right entries. The proof uses wide-tree membership and the Cohn child identities.

## References

* Yasuaki Gyoda and Shuhei Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
  Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.10.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Cohn steps reach every generalized Markov triple whose middle entry is largest.** Let
$k \in \mathbb{N}$ and let $S$ be the integer matrix with rows $(k, 0)$ and $(3k^2 + 3k, k)$.
Call $(P, Q, R) \mapsto (P, PQ - S, Q)$ the left step and $(P, Q, R) \mapsto (Q, QR - S, R)$ the
right step. For every $k$-generalized Markov triple $(a, b, c)$ with $a \le b$ and $c \le b$,
there is a $k$-generalized Cohn triple $(P_0, Q_0, R_0)$ associated with $(1, 1, 1)$ and a
finite sequence of left and right steps taking it to a $k$-generalized Cohn triple associated
with $(a, b, c)$. For any $k$-generalized Cohn triple $(P,Q,R)$ associated with $(a,b,c)$, the
$(1, 2)$-entries of the left step $(P, PQ - S, Q)$ are
$(a, \lfloor (a^2 + kab + b^2)/c \rfloor, b)$ and those of the right step $(Q, QR - S, R)$ are
$(b, \lfloor (b^2 + kbc + c^2)/a \rfloor, c)$: on $(1, 2)$-entries the steps are the left and
right Vieta jumpings of $(a, b, c)$.

Source: Yasuaki Gyoda and Shuhei Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.10. -/
public theorem genCohnTriple_reachable (k : ℕ) :
    (∀ a b c, IsGenMarkovTriple k a b c → a ≤ b → c ≤ b →
      ∃ P₀ Q₀ R₀ w, IsGenCohnTriple k P₀ Q₀ R₀ 1 1 1 ∧
        (let T := genCohnPath k (P₀, Q₀, R₀) w
         IsGenCohnTriple k T.1 T.2.1 T.2.2 a b c)) ∧
    ∀ P Q R a b c d, IsGenCohnTriple k P Q R a b c →
      (genCohnStep k d (P, Q, R)).1 0 1 = (genMarkovVieta k d (a, b, c)).1 ∧
        (genCohnStep k d (P, Q, R)).2.1 0 1 = (genMarkovVieta k d (a, b, c)).2.1 ∧
        (genCohnStep k d (P, Q, R)).2.2 0 1 = (genMarkovVieta k d (a, b, c)).2.2
    := by
  constructor
  · intro a b c h hab hcb
    obtain ⟨P, Q, R, hT⟩ := (wideGenCohnTree_isGenCohnTriple k 0).2 a b c h hab hcb
    obtain ⟨ℓ, w, hw⟩ := hT.mem_wideGenCohnTree hab hcb
    refine ⟨genCohnP1 k ℓ, genCohnQ1 k ℓ, genCohnR1 k ℓ, w,
      (isGenCohnTriple_one_iff k).1 ℓ, ?_⟩
    change IsGenCohnTriple k (wideGenCohnTree k ℓ w).1 (wideGenCohnTree k ℓ w).2.1
      (wideGenCohnTree k ℓ w).2.2 a b c
    simpa only [hw] using hT
  · intro P Q R a b c d h
    cases d
    · rw [genMarkovVieta_false]
      exact h.step.1.upper_right_entries
    · rw [genMarkovVieta_true]
      exact h.step.2.upper_right_entries

end

end MetaMathlibExt
