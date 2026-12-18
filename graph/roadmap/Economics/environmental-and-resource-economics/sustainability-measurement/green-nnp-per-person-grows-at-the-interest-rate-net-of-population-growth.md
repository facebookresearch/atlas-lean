# Green NNP per person grows at the interest rate net of population growth times augmented net investment per person

The source extends its sustainability tests to exponential population growth. Population is $N(t) = e^{nt}$ with $n > 0$. Total utility is $N^{z}u(c)$ with $0 \le z \le 1$, where $c = C/N$ is consumption per person (a vector). Production possibilities $\mathcal S(K, N, t)$ have constant returns to scale, so in per-person variables $(c, i) \in \tilde{\mathcal S}(k, t)$ with $k = K/N$ and $i = I/N = \dot k + nk$. In per-person variables the planner maximizes $\int_0^\infty u(c)e^{-(\rho - zn)t}\, dt$, and the current-value Hamiltonian along the optimal path is

$$
\tilde H^\ast = u(c^\ast) + \tilde\Psi\cdot\dot k^\ast + \psi_t,
$$

with investment prices $\tilde\Psi$ and a co-state $\psi_t$ for time. With $\lambda > 0$ and $\pi > 0$ as on [one-sided unsustainability tests](one-sided-unsustainability-tests.md), real prices are $P = \nabla u(c^\ast)/(\lambda\pi)$ and $Q = \tilde\Psi/(\lambda\pi)$, the individual value of time is $q_t = \psi_t/(\lambda\pi)$, and the real interest rate is

$$
R = \rho + (1 - z)n - \frac{\dot\lambda}{\lambda} - \frac{\dot\pi}{\pi}.
$$

Individual green NNP, augmented green NNP and augmented net investment are

$$
y = P\cdot c^\ast + Q\cdot\dot k^\ast, \qquad y^\dagger = y + q_t, \qquad Q\cdot\dot k^\ast + q_t = Q\cdot(i^\ast - nk^\ast) + q_t.
$$

**Theorem.** Suppose that, on an interval, $c^\ast$, $\dot k^\ast$, $\tilde\Psi$, $\psi_t$, $\lambda$ and $\pi$ are differentiable, and that the following hold:

- (L)

    $$
    \nabla u(c^\ast)\cdot\dot c^\ast + \frac{d}{dt}\big(\tilde\Psi\cdot\dot k^\ast + \psi_t\big) = \dot{\tilde H}^\ast = (\rho - zn)\big(\tilde\Psi\cdot\dot k^\ast + \psi_t\big),
    $$

    Asheim and Weitzman's Lemma 1 for the per-person economy, as the source states it;

- (D) the Divisia condition $\dot P\cdot c^\ast = 0$.

Then

$$
\frac{d}{dt}\big(P\cdot c^\ast + Q\cdot\dot k^\ast + q_t\big) = (R - n)\big(Q\cdot\dot k^\ast + q_t\big), \qquad\text{that is,}\qquad \dot y^\dagger = (R - n)\big(Q\cdot\dot k^\ast + q_t\big).
$$

**Proof.** Put

$$
X = \tilde\Psi\cdot\dot k^\ast + \psi_t = \lambda\pi\,(Q\cdot\dot k^\ast + q_t).
$$

Then

$$
\frac{\dot X}{\lambda\pi} = \frac{d}{dt}\big(Q\cdot\dot k^\ast + q_t\big) + \Big(\frac{\dot\lambda}{\lambda} + \frac{\dot\pi}{\pi}\Big)\big(Q\cdot\dot k^\ast + q_t\big).
$$

Also

$$
\nabla u(c^\ast)\cdot\dot c^\ast/(\lambda\pi) = P\cdot\dot c^\ast = \frac{d}{dt}(P\cdot c^\ast) - \dot P\cdot c^\ast = \frac{d}{dt}(P\cdot c^\ast)
$$

by (D). Dividing (L) by $\lambda\pi > 0$,

$$
\frac{d}{dt}\big(P\cdot c^\ast + Q\cdot\dot k^\ast + q_t\big) = \Big(\rho - zn - \frac{\dot\lambda}{\lambda} - \frac{\dot\pi}{\pi}\Big)\big(Q\cdot\dot k^\ast + q_t\big),
$$

and the bracket equals $R - n$ by the definition of $R$.

This is the source's equation (45), with (49) as its form in augmented variables. The source also argues that the per-person and total formulations have the same investment prices, its (40)–(42), from the maximum principle and a check of the costate equations. Here prices are defined directly in per-person variables, so that argument is not needed for the identity. The Divisia condition (D) follows from the source's (5), $\dot P\cdot C^\ast = 0$, since $c^\ast = C^\ast e^{-nt}$.

## Depends on

- [One-sided unsustainability tests from net investment and green NNP](one-sided-unsustainability-tests.md)

## Proof depends on

None.

## Sources

- J. C. V. Pezzey, "One-sided sustainability tests with amenities, and changes in technology, trade and population", *Journal of Environmental Economics and Management* 48(1):613–631, 2004, <https://doi.org/10.1016/j.jeem.2003.10.002>; version of record: Section 4, assumptions (32)–(35), problems (36) and (38), prices (40)–(42), the interest rate (43), Lemma (44), the relation (45) and definitions (46)–(49), printed pp. 624–626.
