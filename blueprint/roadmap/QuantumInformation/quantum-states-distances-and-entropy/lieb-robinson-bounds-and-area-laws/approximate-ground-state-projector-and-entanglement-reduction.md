# Approximate ground-state projector (AGSP) entanglement bound

An operator $K$ is a $(D, \Delta)$-approximate ground-state projector (AGSP) for a unique ground state $|\Omega\rangle$ across a bipartition $A|B$ if $K|\Omega\rangle = |\Omega\rangle$, $\|K(I - |\Omega\rangle\langle\Omega|)\|^2 \le \Delta$, and $K$ has operator Schmidt rank at most $D$; whenever $D \cdot \Delta \le 1/2$, the entanglement entropy across $A|B$ satisfies $S(\rho_A) \le O(\log D)$.

Let $|\Omega\rangle \in \mathcal{H}_A \otimes \mathcal{H}_B$ be a normalized bipartite state (the unique ground state of a Hamiltonian $H$). Following Arad–Landau–Vazirani (2012, Definition III.1), a linear operator $K$ on $\mathcal{H}_A \otimes \mathcal{H}_B$ is a *$(D, \Delta)$-approximate ground-state projector (AGSP)* for $|\Omega\rangle$ across the cut $A|B$ ($D \ge 1$ integer, $\Delta \in [0, 1)$) if:
- (*Ground-state preservation*) $K|\Omega\rangle = |\Omega\rangle$ and $K(|\Omega\rangle^\perp) \subseteq |\Omega\rangle^\perp$;
- (*Squared shrinking factor*) $\|K(I - |\Omega\rangle\langle\Omega|)\|^2 \le \Delta$;
- (*Bounded operator Schmidt rank*) $K = \sum_{\alpha=1}^D A_\alpha \otimes B_\alpha$ across $A|B$.

(Arad–Landau–Vazirani 2012, Lemmas III.2–III.3 and Corollary III.4) Suppose there exists a $(D, \Delta)$-AGSP for $|\Omega\rangle$ across $A|B$ satisfying the *area-law bootstrap condition*

$$
D \cdot \Delta \le \frac{1}{2}.
$$

**(1) Large product-state overlap.** (Lemma III.2) There exists a normalized product state $|\phi_A\rangle \otimes |\phi_B\rangle$ with squared overlap

$$
\mu^2 = \bigl|\langle \Omega | (\phi_A \otimes \phi_B) \rangle\bigr|^2 \ge \frac{1 - D \Delta}{D} \ge \frac{1}{2 D}.
$$

**(2) Logarithmic entanglement-entropy bound.** (Lemma III.3 and Corollary III.4) Iterating $K$ against the product witness bounds the tail of the Schmidt spectrum of $|\Omega\rangle$ and yields the entanglement-entropy bound

$$
S(\rho_A) \le O(\log D)
$$

(Arad–Landau–Vazirani 2012, Corollary III.4).

## Proof sketch

Let $|\Omega\rangle = \sum_j \sqrt{\lambda_j} |u_j\rangle_A |v_j\rangle_B$ be the Schmidt decomposition with $\lambda_1 \ge \lambda_2 \ge \cdots$, so $\mu^2 = \max_{|\phi_A\rangle, |\phi_B\rangle} |\langle \Omega | \phi_A \phi_B \rangle|^2 = \lambda_1$. Pick any unit product state $|\psi_0\rangle$ with overlap $\mu = |\langle \Omega | \psi_0 \rangle| > 0$, write $|\psi_0\rangle = \mu |\Omega\rangle + \sqrt{1 - \mu^2}|\Omega^\perp\rangle$, and apply $K$: $K|\psi_0\rangle = \mu |\Omega\rangle + \sqrt{1 - \mu^2} K|\Omega^\perp\rangle$ has Schmidt rank at most $D$, so its squared norm $\|K|\psi_0\rangle\|^2 \le \mu^2 + \Delta$ distributes over at most $D$ Schmidt terms, whose largest squared coefficient is bounded by $\mu^2 \|K|\psi_0\rangle\|^2$ (by maximality of $\mu$); comparing with $\mu^2 = |\langle \Omega | K | \psi_0 \rangle|^2 / \|K|\psi_0\rangle\|^2 \cdot \|K|\psi_0\rangle\|^2$ gives $1/D \le \mu^2 / \|K|\psi_0\rangle\|^2 \implies \mu^2 \ge \frac{1 - D\Delta}{D} \ge \frac{1}{2D}$ (Lemma III.2). Applying $K^k$ to $|\psi_0\rangle$ yields a state of Schmidt rank at most $D^k$ whose orthogonal error is at most $\Delta^k / \mu^2 \le 2 D \Delta^k$, bounding the Schmidt tails and yielding $S(\rho_A) \le O(\log D)$ via Lemma III.3 and Corollary III.4.

## Depends on

- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)
- [Von Neumann entropy and Holevo information](../../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)
- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-properties.md)

## Sources

- I. Arad, Z. Landau and U. Vazirani, *Improved one-dimensional area law for frustration-free systems*, Phys. Rev. B 85 (2012), 195145, Section III, Definition III.1, Lemmas III.2–III.3 and Corollary III.4 (arXiv:1111.2970v2). <https://doi.org/10.1103/PhysRevB.85.195145>
- I. Arad, Z. Landau, U. Vazirani and T. Vidick, *Rigorous RG algorithms and area laws for low energy eigenstates in 1D*, Commun. Math. Phys. 356 (2017), 65–105, Section 3. <https://doi.org/10.1007/s00220-017-2973-z>
