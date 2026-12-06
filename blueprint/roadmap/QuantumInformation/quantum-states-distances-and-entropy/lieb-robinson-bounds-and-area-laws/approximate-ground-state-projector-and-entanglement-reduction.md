# Approximate ground-state projector (AGSP) entanglement bound

An operator $K$ is a $(D, \Delta)$-approximate ground-state projector (AGSP) for a unique ground state $|\Omega\rangle$ across a bipartition $A|B$ if $K|\Omega\rangle = |\Omega\rangle$, $\|K(I - |\Omega\rangle\langle\Omega|)\|^2 \le \Delta$, and $K$ increases the Schmidt rank of any vector by at most a factor $D$; whenever $D \cdot \Delta \le 1/2$, the entanglement entropy across $A|B$ satisfies $S(\rho_A) \le O(\log D)$.

Let $|\Omega\rangle \in \mathcal{H}_A \otimes \mathcal{H}_B$ be a normalized bipartite state (the unique ground state of a Hamiltonian $H$). Following Arad–Landau–Vazirani (2012, Definition III.1), a linear operator $K$ on $\mathcal{H}_A \otimes \mathcal{H}_B$ is a *$(D, \Delta)$-approximate ground-state projector (AGSP)* for $|\Omega\rangle$ across the cut $A|B$ ($D \ge 1$ integer, $\Delta \in [0, 1)$) if:
- (*Ground-state preservation*) $K|\Omega\rangle = |\Omega\rangle$ and $K(|\Omega\rangle^\perp) \subseteq |\Omega\rangle^\perp$;
- (*Squared shrinking factor*) $\|K(I - |\Omega\rangle\langle\Omega|)\|^2 \le \Delta$;
- (*Bounded Schmidt-rank increase*) $\mathrm{SR}(K\phi) \le D \cdot \mathrm{SR}(\phi)$ for every vector $\phi$, where $\mathrm{SR}$ is the Schmidt rank across $A|B$.

Operator Schmidt rank at most $D$ ($K = \sum_{\alpha=1}^D A_\alpha \otimes B_\alpha$) is sufficient for the third condition but is not the definition: a swap preserves vector Schmidt rank yet can have arbitrarily large operator Schmidt rank.

(Arad–Landau–Vazirani 2012, Lemmas III.2–III.3 and Corollary III.4) Suppose there exists a $(D, \Delta)$-AGSP for $|\Omega\rangle$ across $A|B$ satisfying the *area-law bootstrap condition*

$$
D \cdot \Delta \le \frac{1}{2}.
$$

**(1) Large product-state overlap.** (Lemma III.2) There exists a normalized product state $|\phi_A\rangle \otimes |\phi_B\rangle$ with squared overlap

$$
\mu^2 = \bigl|\langle \Omega | (\phi_A \otimes \phi_B) \rangle\bigr|^2 \ge \frac{1}{2 D}.
$$

**(2) Logarithmic entanglement-entropy bound.** (Lemma III.3 and Corollary III.4) Iterating $K$ against the product witness bounds the tail of the Schmidt spectrum of $|\Omega\rangle$ and yields the entanglement-entropy bound

$$
S(\rho_A) \le O(\log D)
$$

(Arad–Landau–Vazirani 2012, Corollary III.4).

## Depends on

- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)
- [Von Neumann entropy and Holevo information](../../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)
- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-properties.md)

## Sources

- I. Arad, Z. Landau and U. Vazirani, *Improved one-dimensional area law for frustration-free systems*, Phys. Rev. B 85 (2012), 195145, Section III, Definition III.1, Lemmas III.2–III.3 and Corollary III.4 (arXiv:1111.2970v2). <https://doi.org/10.1103/PhysRevB.85.195145>
- I. Arad, Z. Landau, U. Vazirani and T. Vidick, *Rigorous RG algorithms and area laws for low energy eigenstates in 1D*, Commun. Math. Phys. 356 (2017), 65–105, Section 3. <https://doi.org/10.1007/s00220-017-2973-z>
