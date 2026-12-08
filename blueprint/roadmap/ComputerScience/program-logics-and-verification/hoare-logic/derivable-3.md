# Derivable

Derivability `Derivable body C ⟨P, c, Q⟩` in the partial-correctness calculus with context `C`:
the least relation closed under these rules, where `P ∧ b` stands for `fun z s => P z s ∧ b s`.
`action`: `⟨fun z s => ∀ t ∈ f s, Q z t, action f, Q⟩` in any context; `seq`: from `⟨P, c₁, R⟩` and
`⟨R, c₂, Q⟩` infer `⟨P, seq c₁ c₂, Q⟩`; `ite`: from `⟨P ∧ b, c₁, Q⟩` and `⟨P ∧ ¬ b, c₂, Q⟩` infer
`⟨P, ite b c₁ c₂, Q⟩`; `while`: from `⟨P ∧ b, c, P⟩` infer `⟨P, while b c, P ∧ ¬ b⟩`; `consequence`
(Nipkow's rule): from `⟨P', c, Q'⟩` infer `⟨P, c, Q⟩` when, for all states `s` and `t`,
`∀ z, P' z s → Q' z t` implies `∀ z, P z s → Q z t`; `assumption`: the context `{⟨P, call, Q⟩}`
derives `⟨P, call, Q⟩`; `recursion`: if `{⟨P, call, Q⟩}` derives `⟨P, body, Q⟩`, then the empty
context derives `⟨P, call, Q⟩`.
