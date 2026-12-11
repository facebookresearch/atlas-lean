# Closure under the six quantitative rules

Write `R(P,c,Q)` for membership of a triple. Potentials are ordered and added pointwise.
Write `↑b` for the potential that is zero where `b` holds and infinity elsewhere.
Closure means that the following hold for every choice of the indicated data:

* Skip: `R(P+1, skip, P)`.
* Assignment: `R(s ↦ P(s[x ↦ a(s)])+1, x := a, P)`, evaluating `a` in the old state `s`.
* Sequence: `R(P,c₁,S)` and `R(S,c₂,Q)` imply `R(P,c₁;c₂,Q)`.
* Conditional: `R(P+↑b,c₁,Q)` and `R(P+↑(¬b),c₂,Q)` imply `R(P+1,if b then c₁ else c₂,Q)`.
* Loop: `R(I+↑b,c,I+1)` implies `R(I+1,while b do c,I+↑(¬b))`.
* Consequence: `R(P,c,Q)`, `P ≤ P′` and `Q′ ≤ Q` imply `R(P′,c,Q′)`.
