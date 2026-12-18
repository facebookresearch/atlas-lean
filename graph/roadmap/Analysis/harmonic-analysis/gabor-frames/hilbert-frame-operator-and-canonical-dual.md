# Frame operator, canonical dual, and minimal-norm reconstruction

For any countable frame $(e_i)_{i \in I}$ in a Hilbert space $\mathcal{H}$, the frame operator $S = C^* C$ is positive, self-adjoint, and boundedly invertible; its inverse defines the canonical dual frame $(S^{-1} e_i)_{i \in I}$, which yields unconditionally convergent expansions with minimal $\ell^2$-norm coefficients.

Let $(e_i)_{i \in I}$ be a countable frame in a Hilbert space $\mathcal{H}$ with bounds $0 < A \le B < \infty$, analysis operator $C \colon \mathcal{H} \to \ell^2(I)$, and synthesis operator $D = C^*$. Define the **frame operator** $S = C^* C \colon \mathcal{H} \to \mathcal{H}$ by the unconditionally convergent series $S f = \sum_{i \in I} \langle f, e_i \rangle e_i$. Then:

1. $S$ is bounded, self-adjoint, positive, and invertible in $\mathcal{B}(\mathcal{H})$, with $A I \le S \le B I$ and $B^{-1} I \le S^{-1} \le A^{-1} I$.
2. The **canonical dual frame** $(\tilde{e}_i)_{i \in I} = (S^{-1} e_i)_{i \in I}$ is a frame for $\mathcal{H}$ with frame bounds $B^{-1}$ and $A^{-1}$ and frame operator $S^{-1}$.
3. Every $f \in \mathcal{H}$ admits the unconditionally convergent frame reconstructions

$$
f = \sum_{i \in I} \langle f, \tilde{e}_i \rangle e_i = \sum_{i \in I} \langle f, e_i \rangle \tilde{e}_i.
$$

4. Among all coefficient sequences $c \in \ell^2(I)$ satisfying $f = \sum_{i \in I} c_i e_i$, the canonical frame coefficients $c_i^* = \langle f, \tilde{e}_i \rangle$ uniquely minimize $\|c\|_{\ell^2(I)}$, with $\|c\|_{\ell^2}^2 = \|c^*\|_{\ell^2}^2 + \|c - c^*\|_{\ell^2}^2$. Moreover, $(S^{-1/2} e_i)_{i \in I}$ is a Parseval frame for $\mathcal{H}$.

## Depends on

- [Countable frame in a Hilbert space](hilbert-space-frame.md)
- [Frame operator](../../hilbert-spaces/frames-in-hilbert-spaces/frame-operator.md)
- [Canonical dual frame](../../hilbert-spaces/frames-in-hilbert-spaces/dual-frame.md)
- [Positive bounded operator on a Hilbert space](../../operator-theory/bounded-operators/operators-on-hilbert-space/positive-operators-on-hilbert-spaces/positive-operator-hilbert.md)

## Proof depends on

- [Countable frame in a Hilbert space](hilbert-space-frame.md)
- [Bessel sequences and analysis–synthesis operators](bessel-sequence-and-analysis-synthesis-operators.md)
- [Frame reconstruction formula](../../hilbert-spaces/frames-in-hilbert-spaces/frame-reconstruction.md)
- [The canonical dual frame is a frame](../../hilbert-spaces/frames-in-hilbert-spaces/is-frame-dual-frame.md)
- [Bounded inverse theorem](../../operator-theory/bounded-operators/uniform-boundedness-and-open-mapping/bounded-inverse-theorem.md)
- [Positive bounded operator on a Hilbert space](../../operator-theory/bounded-operators/operators-on-hilbert-space/positive-operators-on-hilbert-spaces/positive-operator-hilbert.md)

## Sources

- R. J. Duffin and A. C. Schaeffer, *A class of nonharmonic Fourier series*, Trans. Amer. Math. Soc. 72 (1952), 341–366, Lemma 1, [doi:10.1090/S0002-9947-1952-0047179-6](https://doi.org/10.1090/S0002-9947-1952-0047179-6).
- O. Christensen, *An Introduction to Frames and Riesz Bases*, 2nd ed., Birkhäuser, 2016, Chapter 5, §5.1 and §5.4, Theorems 5.1.6 and 5.4.2, [doi:10.1007/978-3-319-25613-9](https://doi.org/10.1007/978-3-319-25613-9).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 5, §5.1, Lemma 5.1.6 and Proposition 5.1.4, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
