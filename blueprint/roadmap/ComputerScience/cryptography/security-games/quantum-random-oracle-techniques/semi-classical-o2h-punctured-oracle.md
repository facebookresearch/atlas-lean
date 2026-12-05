# Semi-classical one-way to hiding lemma with punctured oracles

Replacing a subset $S$ of random-oracle inputs by a semi-classical membership measurement sharpens the one-way-to-hiding bound from $2 q \sqrt{P_{\mathrm{guess}}}$ to $2 \sqrt{(d + 1) P_{\mathrm{find}}}$ for depth-$d$ quantum algorithms.

Let $X, Y$ be finite sets, and let $(G, H, S, z)$ be jointly distributed random variables where $G, H : X \to Y$ are functions satisfying $G(x) = H(x)$ for all $x \notin S \subseteq X$, and $z$ is classical auxiliary input. Let $\mathcal{A}$ be a quantum oracle algorithm making queries of total quantum query depth $d \ge 1$ (with at most $q$ queries total; $d \le q$). Define the *semi-classical punctured oracle* $H \setminus S$ which, on each quantum query to $H$, first performs the projective binary measurement $\{P_S, I - P_S\}$ checking whether the query register lies in $S$, records whether any query ever projected onto $S$ (the event $\mathsf{find}$), and then answers with $H$.

**Theorem (Ambainis–Hamburg–Unruh).** Writing $P_{\mathrm{find}} = \Pr[\mathsf{find}]$ for the probability that $\mathcal{A}^{H \setminus S}(z)$ triggers $\mathsf{find}$, the distinguishing advantage between $G$ and $H$ satisfies

$$
\bigl|\Pr[\mathcal{A}^H(z) = 1] - \Pr[\mathcal{A}^G(z) = 1]\bigr| \le 2 \sqrt{(d + 1) P_{\mathrm{find}}},
$$

and the same bound holds with $H \setminus S$ replaced by $G \setminus S$. Furthermore, in the search variant where $\mathcal{B}$ measures a uniformly chosen query among $d$ layers, $P_{\mathrm{find}} \le 4 d P_{\mathrm{guess}}$, recovering the plain O2H bound while providing a strict quadratic improvement in $d$ whenever $P_{\mathrm{find}}$ is bounded directly.

## Proof sketch

Decompose the quantum state of $\mathcal{A}^H$ and $\mathcal{A}^G$ after each of the $d$ query layers into the unmeasured branch that never triggered $P_S$ (identical under $H$, $G$, and $H \setminus S$) and the residual branch accumulated on queries intersecting $S$. By orthogonality of the recorded $\mathsf{find}$-step projections across the $d$ layers and the Cauchy–Schwarz inequality applied to the trace distance between final states, the Euclidean norm of the state difference is at most $2 \sqrt{(d + 1) P_{\mathrm{find}}}$, which bounds the acceptance probability gap.

## Depends on

- [The quantum random oracle model](quantum-random-oracle-model.md)
- [One-way to hiding lemma for reprogramming quantum random oracles](one-way-to-hiding.md)

## Proof depends on

- [The quantum random oracle model](quantum-random-oracle-model.md)
- [One-way to hiding lemma for reprogramming quantum random oracles](one-way-to-hiding.md)

## Sources

- A. Ambainis, M. Hamburg, and D. Unruh, "Quantum Security Proofs Using Semi-classical Oracles", *CRYPTO 2019*, LNCS 11693, Theorem 1 and Corollary 1 ([DOI 10.1007/978-3-030-26951-7_10](https://doi.org/10.1007/978-3-030-26951-7_10)).
