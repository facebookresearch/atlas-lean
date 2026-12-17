# Entropy under powers, independent products and mixtures

Sampling a single trajectory every $k$ steps changes the unit of time. Running two independent trajectories in parallel keeps the clock but adds a second observation at each step. Neither operation is the same as drawing one invariant law at the outset and using it for the entire run.

## Expansion

- For a probability-preserving $T$ and integer $k\ge1$, prove $h(T^k)=k h(T)$. Under $T^k$ the partition recording the first $k$ symbols of a $P$-name reads consecutive blocks of length $k$; the single-symbol partition reads a coarsening. Take suprema to get both bounds. For an automorphism, backward blocks have the same entropy as forward blocks by translation of the time interval, giving $h(T^{-k})=k h(T)$. The zeroth power is the identity even when $h(T)=\infty$.
- For two probability systems on their product σ-algebra with the product law, prove $h(T\times S)=h(T)+h(S)$. On a rectangular partition the two block laws are independent at each block length; independence of successive times within either coordinate is not required. For the upper bound approximate arbitrary finite observations by coarsenings of rectangular partitions, using the algebra of finite unions of rectangles.
- For invariant probabilities $\mu,\nu$ on the same system and $0<t<1$, prove $h_{t\mu+(1-t)\nu}(T)=t h_\mu(T)+(1-t)h_\nu(T)$. Revealing the single choice of law changes an entire block's entropy by at most the binary entropy of $t$. Divide by block length and take limits, then join two test partitions to approximate both suprema at once. The argument allows infinite system entropy.
- Prove that $h_\mu(\varphi^k,\bigvee_{i=0}^{k-1}\varphi^{-i}\alpha)=k\,h_\mu(\varphi,\alpha)$ for every integer $k\ge1$ and every finite measurable [partition](../../../SetTheory/sets-functions-relations/set-partition.md) $\alpha$ (Paulin, 2026–27, proof of Proposition 5.3).
- Prove that $h_\mu(\varphi^k,\alpha)\le h_\mu(\varphi^k,\bigvee_{i=0}^{k-1}\varphi^{-i}\alpha)$ (Paulin, 2026–27, proof of Proposition 5.3).
- Prove that $h_\mu(\varphi^{-1},\alpha)=h_\mu(\varphi,\alpha)$ for an invertible system and every finite measurable partition $\alpha$ (Paulin, 2026–27, solution of Exercise E.35).
- Prove that $H_{\mu\otimes\nu}(\alpha\times\beta)=H_\mu(\alpha)+H_\nu(\beta)$ for finite measurable partitions $\alpha$ of $X$ and $\beta$ of $Y$, where $\alpha\times\beta=\{A\times B : A\in\alpha,\ B\in\beta\}$ (stated without proof in Paulin, 2026–27, solution of Exercise E.36).
- Prove that $(\varphi\times\psi)^{-k}(\alpha\times\beta)=\varphi^{-k}\alpha\times\psi^{-k}\beta$ for every $k\ge0$ (Paulin, 2026–27, solution of Exercise E.36).
- Prove that $(\alpha\vee\alpha')\times(\beta\vee\beta')=(\alpha\times\beta)\vee(\alpha'\times\beta')$ (Paulin, 2026–27, solution of Exercise E.36).
- Prove that $h_{\mu\otimes\nu}(\varphi\times\psi,\alpha\times\beta)=h_\mu(\varphi,\alpha)+h_\nu(\psi,\beta)$ (Paulin, 2026–27, solution of Exercise E.36).
- Prove that $h_{\mu\otimes\nu}(\varphi\times\psi)$ is the supremum of $h_{\mu\otimes\nu}(\varphi\times\psi,\alpha\times\beta)$ over finite measurable partitions $\alpha$ of $X$ and $\beta$ of $Y$ (Paulin, 2026–27, solution of Exercise E.36).
- Prove that for invariant probabilities $\mu,\nu$, $t\in[0,1]$ and a finite measurable partition $\alpha$, $tH_\mu(\alpha)+(1-t)H_\nu(\alpha)\le H_{t\mu+(1-t)\nu}(\alpha)\le tH_\mu(\alpha)+(1-t)H_\nu(\alpha)+\ln 2$ (Paulin, 2026–27, Proposition 5.1).
- Prove that $h_{t\mu+(1-t)\nu}(\varphi,\alpha)=t\,h_\mu(\varphi,\alpha)+(1-t)\,h_\nu(\varphi,\alpha)$ (Paulin, 2026–27, proof of Proposition 5.3).
- Prove that one sequence of finite measurable partitions $(\alpha_n)$ has $h_\mu(\varphi,\alpha_n)\to h_\mu(\varphi)$, $h_\nu(\varphi,\alpha_n)\to h_\nu(\varphi)$ and $h_{t\mu+(1-t)\nu}(\varphi,\alpha_n)\to h_{t\mu+(1-t)\nu}(\varphi)$ (Paulin, 2026–27, proof of Proposition 5.3).

## Depends on

- [KS entropy](../kolmogorov-sinai-entropy/ks-entropy.md)
- [Independent product and mixture tests on finite labels](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md)

## Proof depends on

- [Observation distance and exhaustion](information-in-orbit-names.md)
- [Finite joint-law chain rule](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/shannon-entropy-eq-add-finite-conditiona.md)
- [Zero entropy of the identity](../kolmogorov-sinai-entropy/ks-entropy-id.md)
- [Partition of a set into nonempty pairwise disjoint blocks](../../../SetTheory/sets-functions-relations/set-partition.md)

## Sources

- F. Paulin, [M2 course in ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, Proposition 5.3(6–7), pp. 128–131, and E.35–36 with solutions, pp. 139, 141–142.
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §§9.4–9.6, Propositions 9.15 and 9.18 and E.9.44–45, pp. 90–94.
- Université Paris-Saclay, [M2 ergodic theory, TD 4](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD4_TheoErg2024.pdf), 2024–25, exercise 1, p. 1.
- F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*, M2 notes, preliminary version, PDF dated 27 November 2026 (sha256 d648c5ba3222a3a83c709e99597c90722e4d0eeb8664133e7acf1324efe6c6a2), pp. 128–142.
