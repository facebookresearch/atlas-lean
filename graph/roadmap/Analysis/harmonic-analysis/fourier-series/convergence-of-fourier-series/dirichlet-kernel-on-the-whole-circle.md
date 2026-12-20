# Values of the Dirichlet kernel on the whole circle

For an integer $N\ge0$, let $D_N(t)=\sum_{j=-N}^{N}e^{ijt}$, where $i$ is the imaginary unit. This kernel is $2\pi$-periodic. For every real $t$,

$$
D_N(t)=\begin{cases}
\dfrac{\sin((N+\tfrac12)t)}{\sin(t/2)}, & t\notin 2\pi\mathbb Z,\\[4pt]
2N+1, & t\in 2\pi\mathbb Z.
\end{cases}
$$

As $t\to0$ the quotient tends to $2N+1$. At the opposite point of the circle, $D_N(\pi)=(-1)^N$.

## Depends on

- [Symmetric finite geometric sum](symmetric-geometric-sum.md)
- [Half-angle form of the geometric quotient](half-angle-form-of-the-geometric-quotient.md)
- [Complex exponential of an integer multiple](exponential-of-an-integer-multiple.md)
- [Complex sine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-sine.md)

## Proof depends on

- [Fourier characters of the circle of length 2π at real points](fourier-coe-two-pi.md)
- [Value of the complex exponential at zero](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): continuity of the summands.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Sine of a complex sum](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/sine-of-a-complex-sum.md)
- [Complex sine on the real axis](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-sine-on-the-real-axis.md)

## Sources

- Juha Kinnunen, [*Partial Differential Equations*](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=33), Aalto University lecture notes, 2025, [§2.8, definition before (2.44), p. 29](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=32) (symmetric sum), Lemma 2.45 and proof, p. 30 (periodicity, sine quotient, value at $0$ and limit as $t\to0$, value at $\pi$; the notes write the condition of the quotient as $t\ne0$, and their substitution $a=e^{it}$ needs $e^{it}\ne1$, that is $t\notin2\pi\mathbb Z$), and [§2.6, (2.40), p. 26](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=29) (exponential identities).

## Related topics

- [The Dirichlet kernel has integral one](../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/integral-dirichlet-sum.md)
