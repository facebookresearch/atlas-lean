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

Conventions: $\hbar = c = 1$; $E = (m^2 + \mathbf{p}^2)^{1/2}$ when the page is applied to a particle of mass $m$; replacing $m$ by $m - i\delta'$ with $\delta' > 0$ makes $E$ acquire a negative imaginary part, which is the hypothesis $E_\delta = E - i\delta$ here. The opposite prescription (both poles below the axis) gives the retarded kernel, zero for $t < 0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

For $t > 0$ close the contour in the lower half plane, where $e^{-ip_4 t}$ decays, and pick up the residue at $E_\delta$ (clockwise, factor $-2\pi i$); for $t < 0$ close above and pick up $-E_\delta$. Jordan's lemma applies since the rational factor is $O(|p_4|^{-2})$; at $t = 0$ either closure works. Convergence as $\delta \to 0^+$ follows from the closed form. Physlib states the Clifford relation for its chiral-basis $\gamma$ matrices; the matrix identity above is a direct consequence. Physlib's Klein–Gordon library already treats the retarded kernel as a boundary value of the resolvent; this page is the time-ordered (Feynman) choice of poles, which it does not yet contain.

## Sources

- R. P. Feynman, "The Theory of Positrons", Physical Review 76 (1949), 749–759, Sec. 6, Eqs. (31)–(33) and the pole rule that follows them, p. 757; the kernel $K_{+}$ of Eq. (17), p. 752. https://doi.org/10.1103/PhysRev.76.749
