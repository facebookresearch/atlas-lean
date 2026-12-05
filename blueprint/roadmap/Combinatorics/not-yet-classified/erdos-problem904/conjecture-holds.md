# Conjecture holds

Resolved true: Bollobas-Nikiforov (EJC 12 (2005) N21) abstract: for every r>=2, if m>=t_r(n)
then some r-clique has degree sum >= 2rm/n. Lean uses Mathlib turanGraph n r (r parts, so
t_r(n)) and r in [2,n] (r>n is forced out since T(n,r)=K_n has no r-clique). The pinned plby
Lean file proves erdos904 for r in [1,n], which implies the local target. Polarity holds; data
targets n and turanNumber move as definitions. This records external mathematics; no external
Lean proof was replayed or imported by this migration. Source: B. Bollobas and V. Nikiforov, The
Sum of Degrees in Cliques, Electron. J. Combin. 12 (2005) N21, https://doi.org/10.37236/1988;
plby/lean-proofs Erdos904.lean at 8822f7d,
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/v4.29.1/ErdosProblems/Erdos904.lean;
Erdos Problems #904, https://www.erdosproblems.com/904. Moved from
`OpenConjectures/Combinatorics/ErdosProblem904`.
