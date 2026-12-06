# p-value merging function

**p-value merging function** (Vovk and Wang 2020, Section 2). Let $K \in \mathbb{N}$. A
function $F : [0, 1]^K \to \mathbb{R}$ (here `Fin K → unitInterval`, with the coordinatewise
order and the product of the Borel σ-algebras of the factors) is a merging function if

* $F$ is increasing: $F(p) \le F(q)$ whenever $p_k \le q_k$ for every $k$;
* $F$ is measurable;
* $F(p) \ge 0$ for every $p$, so that $F$ maps $[0, 1]^K$ to $[0, \infty)$;
* for every probability space $(\Omega, \mathbb{P})$ with $\Omega$ in `Type` and all random
  variables $U_1, \dots, U_K : \Omega \to [0, 1]$, each uniformly distributed on $[0, 1]$ and
  with arbitrary dependence, $F(U_1, \dots, U_K)$ is a p-variable:
  $\mathbb{P}(F(U_1, \dots, U_K) \le t) \le t$ for every $t \in [0, 1]$ (`IsValidPValue`).
