# Feynman's pole prescription sends positive energies forward and negative energies backward in time

Giving the mass a small negative imaginary part fixes how the energy integral of $(p_4^2 - E^2)^{-1}$ passes its poles. The result is $e^{-iE|t|}$: positive-energy waves for $t > 0$, and for $t < 0$ negative-energy waves, which Feynman reads as positrons.

**Theorem.** Let $E > 0$, $0 < \delta < E$, $E_\delta = E - i\delta$ and $t \in \mathbb{R}$. The function $p_4 \mapsto e^{-ip_4 t}\,(p_4^2 - E_\delta^2)^{-1}$ is integrable on $\mathbb{R}$ and

$$
\frac{1}{2\pi} \int_{\mathbb{R}} \frac{e^{-ip_4 t}}{p_4^2 - E_\delta^2}\, dp_4 = \frac{-i}{2E_\delta}\, e^{-iE_\delta |t|} .
$$

Hence, as $\delta \to 0^+$, the left side tends to $-\dfrac{i}{2E}\, e^{-iE|t|}$ for each $t$, uniformly on bounded sets of $t$ (not on all of $\mathbb{R}$, since $e^{-\delta|t|} \to 1$ only locally uniformly).

Reading of the result: for $t > 0$ only the pole $p_4 = E_\delta$, with positive real part, contributes, and the amplitude varies as $e^{-iEt}$. For $t < 0$ only $p_4 = -E_\delta$ contributes, and the amplitude varies as $e^{+iEt} = e^{-iE|t|}$: a negative-energy component traveling toward the past, with the phase of a positive energy $E$ in the forward direction.

**Matrix denominator.** In the same section Feynman writes the Dirac kernel as $(\not p - m)^{-1}$ with $\not p = p_\mu \gamma^\mu$ and uses

$$
(\not p - m)^{-1} = (\not p + m)\,(p^2 - m^2)^{-1}, \qquad p^2 \ne m^2,
$$

which holds because $(\not p - m)(\not p + m) = (p^2 - m^2)\,1$ by the Clifford relation $\gamma^\mu\gamma^\nu + \gamma^\nu\gamma^\mu = 2\eta^{\mu\nu}$. So the pole prescription on $p^2 - m^2$ fixes it for the matrix kernel too.

Conventions: $\hbar = c = 1$; $E = (m^2 + \mathbf{p}^2)^{1/2}$ when the page is applied to a particle of mass $m > 0$. Feynman's rule replaces $m$ by $m - i\delta'$ with $\delta' > 0$ (p. 757). The root $E'$ of $E'^2 = (m - i\delta')^2 + \mathbf{p}^2$ with positive real part is then $E' = \tilde E - i\delta$ with $\tilde E = \operatorname{Re} E' > 0$ and $\delta = m\delta'/\tilde E > 0$ (compare the imaginary parts of $E'^2$), so the theorem applies with $\tilde E$ in place of $E$ whenever $\delta < \tilde E$. As $\delta' \to 0^+$, $\tilde E \to E$ and $\delta \to 0$, so the two shifts give the same limiting prescription; at finite $\delta'$ the pole $E'$ differs from $E - i\delta$ when $\mathbf{p} \ne 0$, since then $\tilde E \ne E$. The opposite prescription (both poles below the axis) gives the retarded kernel, zero for $t < 0$; Feynman states this for a positive imaginary part of $p_4$, which gives the kernel $K_0$, zero for $t_2 < t_1$ (p. 757).

## Depends on

None.

## Proof depends on

None.

## Expansion

For $t > 0$ close the contour in the lower half plane, where $e^{-ip_4 t}$ decays, and pick up the residue at $E_\delta$ (clockwise, factor $-2\pi i$); for $t < 0$ close above and pick up $-E_\delta$. Jordan's lemma applies since the rational factor is $O(|p_4|^{-2})$; at $t = 0$ either closure works. Convergence as $\delta \to 0^+$ follows from the closed form. The matrix identity above is a direct consequence of the Clifford relation. The retarded kernel is the boundary value with both poles below the real axis; this page is the time-ordered (Feynman) choice.

## Sources

- R. P. Feynman, "The Theory of Positrons", Physical Review 76 (1949), 749–759, Sec. 6, Eqs. (31)–(33), the identity $(\not p - m)^{-1} = (\not p + m)(p^2 - m^2)^{-1}$, the rule that $m$ "is considered to have an infinitesimal negative imaginary part", the $p_4$ integration with poles at $\pm E$ and the contribution $-(2E)^{-1}\exp(-iE(t_2 - t_1))$ for $t_2 > t_1$, p. 757; the kernel $K_{+}$ of Eq. (17), p. 752. https://doi.org/10.1103/PhysRev.76.749. Open copy of the published article (a scan of the journal pages) in the author's institutional repository: https://authors.library.caltech.edu/records/vysv7-c2b63 (pp. 752 and 757 are pages 4 and 9 of the file)
