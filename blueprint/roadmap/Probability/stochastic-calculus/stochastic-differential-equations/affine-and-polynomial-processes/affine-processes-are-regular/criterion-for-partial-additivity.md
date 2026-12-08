# A criterion for partial additivity

Let $X$ be a stochastically continuous [affine process](affine-process-kst.md), with $\Phi$ and $\psi$ extended to $\mathcal Q$ by the
[extension lemma](extension-of-the-transform-to-q.md). Then $X$ is [partially additive](partially-additive-affine-process.md) if and only if
$\psi_J(t, u) = u_J$ for all $(t, u) \in \mathcal Q$ with $u \in i\mathbb{R}^d$, and this holds if and only if $\psi_J(t, u) = u_J$ for all $(t, u) \in \mathcal Q$.

The condition is stated on $\mathcal Q$: off $\mathcal Q$ the transform vanishes and $\psi$ is not determined by the process.

## Depends on

- [Partially additive affine process](partially-additive-affine-process.md)
- [Extension of the transform of an affine process](extension-of-the-transform-to-q.md)

## Proof depends on

- [Semi-flow properties of the transform of an affine process](semi-flow-properties-of-the-transform.md)
- [The real-valued components of the exponent are linear](real-components-of-the-exponent-are-linear.md)

The argument is written out here:

1. *Partially additive implies $\psi_J = u_J$ on imaginary $u$.* Let $(t, u) \in \mathcal Q$ with $u \in i\mathbb{R}^d$. Combining the definition of partial
   additivity with the affine form gives

    $$
    \Phi(t, u)e^{\langle x, \psi(t, u)\rangle} = e^{\langle x_J, u_J\rangle}\Phi(t, u)e^{\langle x_I, \psi_I(t, u)\rangle}
    $$

    for all $x \in D$.
    On $\mathcal Q$, $\Phi(t, u) \ne 0$, so $e^{\langle x_J, w\rangle} = 1$ for all $x_J \in \mathbb{R}^n$, where $w = \psi_J(t, u) - u_J$. Since $\psi(t, u) \in \mathcal U$, $\mathrm{Re}\,\psi_J = 0$,
    so $w = iv$ with $v \in \mathbb{R}^n$; taking $x_J = \varepsilon v$ gives $\varepsilon|v|^2 \in 2\pi\mathbb{Z}$ for every $\varepsilon > 0$, hence $v = 0$.

2. *The converse.* Let $(t, u) \in \mathbb{R}_{\ge0} \times i\mathbb{R}^d$. If $(t, u) \in \mathcal Q$, then

    $$
    \mathbb E^x[e^{\langle X_t, u\rangle}] = \Phi(t, u)e^{\langle x_I, \psi_I(t, u)\rangle}e^{\langle x_J, u_J\rangle} = e^{\langle x_J, u_J\rangle}\mathbb E^{(x_I,0)}[e^{\langle X_t, u\rangle}].
    $$

    If $(t, u) \notin \mathcal Q$,
    both sides are $0$ by the extension lemma.

3. *Imaginary $u$ suffices for all of $\mathcal Q$.* By the linearity of the real-valued components, $\psi_J(t, u) = e^{t\beta}u_J$ on $\mathcal Q$. For
   $j \in J$, the point $u^{(j)} = (0, ie_j)$ lies in $\mathcal U$, and since $\mathcal Q$ is open in $\mathbb{R}_{\ge0} \times \mathcal U$ and contains $\{0\} \times \mathcal U$, there is
   $t_j > 0$ with $(t, u^{(j)}) \in \mathcal Q$ for $t < t_j$. If $\psi_J = u_J$ on the imaginary points of $\mathcal Q$, then $e^{t\beta}e_j = e_j$ for all $j$ and
   $t < \min_j t_j$, so $e^{t\beta} = \mathrm{id}$ for small $t$, hence $\beta = 0$ and $\psi_J(t, u) = u_J$ on all of $\mathcal Q$. The reverse implication is immediate.

## Sources

- Martin Keller-Ressel, Walter Schachermayer and Josef Teichmann, "Affine processes are regular", *Probability Theory and Related Fields* 151(3–4):591–611, 2011, <https://doi.org/10.1007/s00440-010-0309-4>, Section 4, Lemma 4.2. Read in the publisher's free-to-read published version.
