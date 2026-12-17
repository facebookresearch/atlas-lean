# Welch lower bound on mutual coherence

Any overcomplete collection of $m > d \ge 1$ unit vectors in $\mathbb{R}^d$ or $\mathbb{C}^d$ has mutual coherence at least $\sqrt{(m - d)/(d(m - 1))}$, imposing a geometric floor on superposition interference that is sharp whenever equiangular tight frames exist.

Let $d \ge 1$ and $m > d$ be integers, and let $D = [d_1, \dots, d_m] \in \mathbb{K}^{d \times m}$ ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$) have unit-norm columns $\|d_j\|_2 = 1$ for all $j \in \{1, \dots, m\}$.

Then the mutual coherence of $D$ satisfies the **Welch bound**:

$$
\mu(D) \ge \sqrt{\frac{m - d}{d(m - 1)}}.
$$

Equality holds if and only if $D$ is an **equiangular tight frame** (meaning $D D^* = \frac{m}{d} I_d$ and $|\langle d_i, d_j \rangle| = \mu(D)$ for all $i \ne j$).

## Depends on

- [Mutual coherence of a unit-norm dictionary or frame](mutual-coherence-of-a-unit-norm-frame.md)
- [Tight frames have scalar frame operator](../../../../Analysis/hilbert-spaces/frames-and-riesz-bases/frames-in-hilbert-spaces/frame-operator-eq-smul-one-of-is-tight-f.md)

## Proof depends on

- [Mutual coherence of a unit-norm dictionary or frame](mutual-coherence-of-a-unit-norm-frame.md)
- [Tight frames have scalar frame operator](../../../../Analysis/hilbert-spaces/frames-and-riesz-bases/frames-in-hilbert-spaces/frame-operator-eq-smul-one-of-is-tight-f.md)

## Sources

- L. R. Welch, *Lower bounds on the maximum cross correlation of signals*, IEEE Transactions on Information Theory 20(3) (1974), 397–399, Theorem (for $k = 1$). <https://doi.org/10.1109/TIT.1974.1055219>
- T. Strohmer and R. W. Heath, Jr., *Grassmannian frames with applications to coding and communication*, Applied and Computational Harmonic Analysis 14(3) (2003), 257–275, Theorem 2.3. <https://doi.org/10.1016/S1063-5203(03)00023-X>
- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser, 2013, Theorem 5.7. <https://doi.org/10.1007/978-0-8176-4948-7>
