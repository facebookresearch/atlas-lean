# Vector potential and field of a magnetic dipole

The vector potential $\mu_0 m \times r/(4\pi |r|^3)$ of a magnetic moment $m$ has curl $\mu_0 (3(m\cdot\hat r)\hat r - m)/(4\pi |r|^3)$: away from the origin a magnetic dipole has the same field pattern as an electric dipole.

Let $\mu_0 > 0$ and $m \in \mathbb R^3$, and on $\mathbb R^3 \setminus \{0\}$ define

$$A(r) = \frac{\mu_0}{4\pi}\, \frac{m \times r}{|r|^3} .$$

Then on $\mathbb R^3 \setminus \{0\}$, with $\hat r = r/|r|$,

$$B = \nabla \times A = \frac{\mu_0}{4\pi}\, \frac{3 (m \cdot \hat r)\hat r - m}{|r|^3}, \qquad \nabla\cdot A = 0, \qquad \nabla\cdot B = 0, \qquad \nabla\times B = 0,$$

and $B = -\mu_0 \nabla\psi$ with the magnetic scalar potential $\psi(r) = m \cdot r/(4\pi |r|^3)$. In the units of the source, $\mu_0 = 1/(\epsilon_0 c^2)$.

## Remarks

The source's claims beyond the statement above.

Feynman, Leighton and Sands, Volume II, Section 14–5, Eq. (14.33) and the sentences after it, where $\mu$ is the magnetic moment: "The vector potential of a small plane loop of *any* shape (circle, triangle, etc.) is also given by Eqs. (14.30) and (14.31) provided we replace $Iab$ by"

$$\mu=I\cdot(\text{area of the loop}). \qquad (14.33)$$

"We leave the proof of this to you. We can put our equation in vector form if we define the direction of the vector $\boldsymbol\mu$ to be the normal to the plane of the loop, with a positive sense given by the right-hand rule (Fig. 14–8)."

## Expansion

Since $\nabla(1/|r|) = -r/|r|^3$ and $\nabla\times(f m) = \nabla f\times m$ for constant $m$, $A = \frac{\mu_0}{4\pi}\nabla\times(m/|r|)$, so $\nabla\cdot A = 0$. Then $\nabla\times\nabla\times(m/|r|) = \nabla\big(m\cdot\nabla(1/|r|)\big) - m\,\Delta(1/|r|)$, and $\Delta(1/|r|) = 0$ off the origin, so $B = -\frac{\mu_0}{4\pi}\nabla\big(m\cdot r/|r|^3\big) = -\mu_0\nabla\psi$; differentiating gives the dipole formula. $\nabla\cdot B = -\mu_0\Delta\psi = 0$ because $\psi = -m\cdot\nabla(1/|r|)/(4\pi)$ is a derivative of a harmonic function, and $\nabla\times B = 0$ as $B$ is a gradient.

Proof prerequisites:

- [The function 1/|x| is harmonic on ℝ³ away from the origin](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/laplacian-inv-norm-eq-zero.md)

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 14-5, Eqs. (14.28)–(14.36); free online edition, California Institute of Technology, [Chapter 14](https://www.feynmanlectures.caltech.edu/II_14.html).
