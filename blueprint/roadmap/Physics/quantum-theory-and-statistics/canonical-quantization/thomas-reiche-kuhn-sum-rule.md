# Thomas–Reiche–Kuhn sum rule

If position and momentum obey the canonical commutation relation and the Hamiltonian moves position at velocity $P/m$, then for every normalized energy eigenvector the transition energies weighted by squared position matrix elements sum to $\hbar^2/(2m)$. Historically it is associated with the quantum condition of matrix mechanics (attribution only).

**Theorem.** Let $V$ be a complex inner product space, $\hbar > 0$, $m > 0$, and let $X, P, H : V \to V$ be linear maps with $X$ and $H$ symmetric ($\langle Xu, v \rangle = \langle u, Xv \rangle$ and likewise for $H$) such that on all of $V$

$$
XP - PX = i\hbar\, \mathrm{id}_V, \qquad HX - XH = -\frac{i\hbar}{m}\, P .
$$

Let $\psi \in V$ with $\|\psi\| = 1$ and $H\psi = E\psi$. Then

1. $E \in \mathbb R$ and $\langle X\psi, H X\psi \rangle - E\, \|X\psi\|^2 = \dfrac{\hbar^2}{2m}$;
2. if $(\varphi_k)_{k \in K}$ is an orthonormal family in $V$ with $H\varphi_k = E_k \varphi_k$ and $X\psi$ is a finite linear combination of the $\varphi_k$, then

$$
\sum_{k \in K} (E_k - E)\, |\langle \varphi_k, X\psi \rangle|^2 = \frac{\hbar^2}{2m} ,
$$

a sum with finitely many nonzero terms.

The relation $HX - XH = -(i\hbar/m)P$ holds for $H = P^2/(2m) + U$ whenever $U$ commutes with $X$, as a potential energy $U(X)$ does. No nonzero finite-dimensional $V$ satisfies the hypotheses, by [the vanishing trace of a finite-dimensional commutator](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/no-finite-dim-canonical-commutator.md); in applications $V$ is an invariant dense domain, such as the finitely supported sequences in $\ell^2(\mathbb N)$ for the harmonic oscillator, or the Schwartz functions.

*Example (the harmonic oscillator in matrix form).* On finitely supported sequences let $a e_n = \sqrt n\, e_{n-1}$, $a^\dagger e_n = \sqrt{n+1}\, e_{n+1}$, $X = \sqrt{\hbar/(2m\omega)}\,(a + a^\dagger)$, $P = i\sqrt{m\hbar\omega/2}\,(a^\dagger - a)$ and $H = P^2/(2m) + m\omega^2 X^2/2$. Then $H e_n = \hbar\omega(n + \tfrac12)\, e_n$, $X e_n$ has components only along $e_{n \pm 1}$, and part 2 reads $\hbar\omega\, \tfrac{\hbar (n+1)}{2m\omega} - \hbar\omega\, \tfrac{\hbar n}{2m\omega} = \tfrac{\hbar^2}{2m}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The two relations give $X(HX - XH) - (HX - XH)X = -\tfrac{i\hbar}{m}(XP - PX) = \tfrac{\hbar^2}{m}\,\mathrm{id}_V$. Take the inner product with $\psi$ on both sides; by symmetry of $X$ and $H$, $\langle \psi, XHX\psi \rangle = \langle X\psi, HX\psi \rangle$, $\langle \psi, X X H\psi \rangle = E\|X\psi\|^2$ and $\langle \psi, H X X\psi \rangle = \overline{E}\|X\psi\|^2$, with $E = \overline E$ because $E = \langle \psi, H\psi \rangle$ is real. This yields part 1. For part 2 expand $X\psi = \sum_k c_k \varphi_k$ with $c_k = \langle \varphi_k, X\psi \rangle$; then $\langle X\psi, HX\psi \rangle = \sum_k E_k |c_k|^2$ and $\|X\psi\|^2 = \sum_k |c_k|^2$.

## Sources

Support (read for this page):

- "Oscillator strength", *Wikipedia*, revision 1292765967, section "Thomas–Reiche–Kuhn sum rule" ([permanent link](https://en.wikipedia.org/w/index.php?title=Oscillator_strength&oldid=1292765967)): the sum rule derived from $[H, x]$ and $[p_x, x] = -i\hbar$ in an eigenbasis of $H = p^2/(2m) + V$.

Attribution (originals were not consulted; cited for attribution only):

- W. Heisenberg, "Über quantentheoretische Umdeutung kinematischer und mechanischer Beziehungen", *Zeitschrift für Physik* 33 (1925), 879–893, [doi:10.1007/BF01328377](https://doi.org/10.1007/BF01328377)
- M. Born and P. Jordan, "Zur Quantenmechanik", *Zeitschrift für Physik* 34 (1925), 858–888, [doi:10.1007/BF01328531](https://doi.org/10.1007/BF01328531)
- W. Thomas, "Über die Zahl der Dispersionselektronen, die einem stationären Zustande zugeordnet sind", *Die Naturwissenschaften* 13 (1925), 627, [doi:10.1007/BF01558908](https://doi.org/10.1007/BF01558908), and W. Kuhn, "Über die Gesamtstärke der von einem Zustande ausgehenden Absorptionslinien", *Zeitschrift für Physik* 33 (1925), 408–412, [doi:10.1007/BF01328322](https://doi.org/10.1007/BF01328322)

Scope: the abstract inner-product-space form, with $X$, $P$, $H$ on an invariant domain, is a proposed modern specialization of the support's derivation, unverified against the original texts; the oscillator example is a direct computation.
