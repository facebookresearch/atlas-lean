# Naturality of `Φ`

Let $\mathcal{O}$ be a commutative ring, $A$ a commutative
$\mathcal{O}$-algebra, and $M$, $M'$ $A$-modules with compatible $\mathcal{O}$-actions, with
$\omega_A$, $M^*$ and $\Phi$ as in `Module.ODual.homEquiv`. For every $A$-linear
$f \colon M \to M'$ and $\psi \in \operatorname{Hom}_A(M', \omega_A)$,
$\Phi_M(\psi \circ f) = \Phi_{M'}(\psi) \circ f$. In particular, for an $A$-linear
$f \colon M \to M$, $\Phi_M$ carries $\psi \mapsto \psi \circ f$ on
$\operatorname{Hom}_A(M, \omega_A)$ to the $\mathcal{O}$-dual
$f^* \colon \varphi \mapsto \varphi \circ f$ on $M^*$ (`Module.ODual.dualMap f`), which is
$A$-linear.

## Sources

- the naturality is applied in B. Conrad, *The Shimura construction in weight 2*, appendix to K. A. Ribet and W. A. Stein, *Lectures on Serre's conjectures*, §5.3, proof of Lemma 5.17, p. 71; the general statement is proved here directly.
