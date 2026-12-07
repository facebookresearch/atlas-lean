# Affine processes are Feller processes

Let $X$ be a stochastically continuous [affine process](affine-process-kst.md) with semigroup $P_tf(x) = \mathbb E^x[f(X_t)]$. Then $X$ is a Feller
process: $P_t$ maps $C_0(D)$, the continuous functions on $D$ vanishing at infinity, into $C_0(D)$ for every $t \ge 0$, and $P_tf(x) \to f(x)$ as
$t \to 0$ for every $f \in C_0(D)$ and $x \in D$.

## Depends on

- [Affine process with a possibly vanishing transform](affine-process-kst.md)

## Proof depends on

- [Extension of the transform of an affine process](extension-of-the-transform-to-q.md)
- [The real-valued components of the exponent are linear](real-components-of-the-exponent-are-linear.md)
- [The exponent maps the interior of the domain into itself](exponent-preserves-the-interior.md)
- [Bounded convergence theorem](../../../../../MeasureTheory/integration/bounded-convergence-theorem/tendsto-integral-of-bounded-convergence.md)

The source obtains $P_tf(x) \to f(x)$ from stochastic continuity and dominated convergence: $f \in C_0(D)$ is bounded and uniformly
continuous and $X_t \to x$ in probability under $\mathbb P^x$, so $f(X_t) \to f(x)$ in probability and the bounded convergence theorem applies.
The source shows that the linear span of the functions

$$
x \mapsto e^{\langle u_I, x_I\rangle}\int_{\mathbb{R}^n} f_{iy}(x_J)g(y)\,dy,
$$

with $\mathrm{Re}\,u_I < 0$ and
$g$ smooth with compact support, is dense in $C_0(D)$ by a Stone–Weierstrass theorem for locally compact spaces, and that $P_t$ maps it into
$C_0(D)$ by the Riemann–Lebesgue lemma on $\mathbb{R}^n$; neither result has a page here.

## Expansion

- Add planned pages for the locally compact Stone–Weierstrass theorem and the Riemann–Lebesgue lemma on $\mathbb{R}^n$, and link them under `## Proof depends on`.

## Sources

- Martin Keller-Ressel, Walter Schachermayer and Josef Teichmann, "Affine processes are regular", *Probability Theory and Related Fields* 151(3–4):591–611, 2011, <https://doi.org/10.1007/s00440-010-0309-4>, Section 3, Theorem 3.5 and its proof; the two properties stated are the ones the proof establishes. Read in the publisher's free-to-read published version.
