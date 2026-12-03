# Rest mass of the product of a perfectly inelastic collision

If two particles of rest masses $m_1, m_2>0$ merge into one particle while total energy and momentum are conserved, the product's rest mass satisfies $M \ge m_1+m_2$, with equality iff the two velocities were equal; for equal masses $m$ meeting head-on with speeds $v$, $M = 2m/\sqrt{1-v^2/c^2}$.

Let particles $i=1,2$ have rest masses $m_i>0$, velocities $\mathbf v_i$ with $|\mathbf v_i|<c$, and energy and momentum $E_i$, $\mathbf p_i$ as on [the energy–momentum page](relativistic-energy-and-momentum.md). Suppose a single particle of rest mass $M>0$ has energy $E_1+E_2$ and momentum $\mathbf p_1+\mathbf p_2$. Then

$$M^2c^4 = (E_1+E_2)^2 - |\mathbf p_1+\mathbf p_2|^2c^2 = m_1^2c^4 + m_2^2c^4 + 2m_1m_2c^4\,\gamma_1\gamma_2\left(1 - \frac{\mathbf v_1\cdot\mathbf v_2}{c^2}\right),$$

and $\gamma_1\gamma_2(1-\mathbf v_1\cdot\mathbf v_2/c^2)\ge1$ with equality iff $\mathbf v_1=\mathbf v_2$. Hence $M\ge m_1+m_2$, with equality iff $\mathbf v_1 = \mathbf v_2$. The product moves with velocity $(\mathbf p_1+\mathbf p_2)c^2/(E_1+E_2)$. In the symmetric case $m_1=m_2=m$, $\mathbf v_1 = -\mathbf v_2$, $|\mathbf v_i| = v$: the product is at rest and $M = 2\gamma m$, so the kinetic energy $2(\gamma-1)mc^2$ before the collision equals $(M-2m)c^2$.

## Depends on

- [Relativistic energy and momentum of a particle](relativistic-energy-and-momentum.md)

## Proof depends on

- [Relativistic energy and momentum of a particle](relativistic-energy-and-momentum.md)

## Expansion

Expand the square and use $E_i^2-|\mathbf p_i|^2c^2 = m_i^2c^4$. The factor $\gamma_1\gamma_2(1-\mathbf v_1\cdot\mathbf v_2/c^2)$ is the Lorentz factor of the relative velocity, so it is at least $1$; directly, it equals the reversed Cauchy–Schwarz inequality for the future timelike vectors $\gamma_i(c,\mathbf v_i)$, with equality iff they are proportional, that is iff $\mathbf v_1 = \mathbf v_2$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 16-4: [Chapter 16](https://www.feynmanlectures.caltech.edu/I_16.html).
- D. Tong, *Dynamics and Relativity*, [lecture notes](https://davidtong.org/pdfs/teaching/dynamics-and-relativity/dynrel.pdf), University of Cambridge, §7.5.1: conservation of four-momentum and, in the rest frame of the single particle, $m_1c^2 = \sqrt{|\mathbf p_2|^2c^2 + m_2^2c^4} + \sqrt{|\mathbf p_3|^2c^2 + m_3^2c^4} \ge (m_2 + m_3)c^2$ for a decay, the reverse of the merger here.
- A. Einstein, Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig?, *Annalen der Physik* 323 (1905) 639–641, [doi:10.1002/andp.19053231314](https://doi.org/10.1002/andp.19053231314).
