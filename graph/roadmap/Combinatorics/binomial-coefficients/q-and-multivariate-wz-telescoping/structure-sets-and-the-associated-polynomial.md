# Structure sets and the associated polynomial of a multivariate proper hypergeometric term

A structure set is the finite set of shifts an ansatz is allowed to use; the associated polynomial turns the ansatz's rational equation into a polynomial one, so that searching for a $\mathbf{k}$-free recurrence over a given structure set is solving a finite homogeneous linear system.

Let $t$ be a proper hypergeometric term in $n$ and $\mathbf{k} = (k_1, \dots, k_r)$, with additional parameters $\boldsymbol{\lambda}$, written as

$$
t(n, \mathbf{k}) = P(n, \mathbf{k})\,
\frac{\prod_{p=1}^{pp} \Gamma(a_p n + \mathbf{b}_p \cdot \mathbf{k} + c_p)}
{\prod_{q=1}^{qq} \Gamma(u_q n + \mathbf{v}_q \cdot \mathbf{k} + w_q)}\,
x_0^{n} x_1^{k_1} \cdots x_r^{k_r},
$$

in the Gamma-function form the source uses, with $P$ a polynomial, $a_p \in \mathbb{Z}$, $\mathbf{b}_p \in \mathbb{Z}^r$, $u_q \in \mathbb{Z}$, $\mathbf{v}_q \in \mathbb{Z}^r$, the $c_p$, $w_q$ and $x_s$ polynomials in the parameters, and the linear forms in the arguments called the **numerator** and **denominator factorial expressions** of $t$; let $F_t$ be the function it defines on its domain $D_t$, where $m = r + 1$. A factorial is $x! = \Gamma(x + 1)$, so a term written with factorials is of this form with each $c_p$ and $w_q$ raised by one.

**Definition (Wegschaider, Definition 2.6).** A **structure set** for $t$ is a finite nonempty set $\mathcal{S} \subset \mathbb{Z}^m$ of shifts, where $m$ is the number of hypergeometric variables.

**Definition (Wegschaider, Definition 2.7).** The term $F_t$ satisfies a **$\mathbf{k}$-free recurrence** over $\mathcal{S}$ when there are polynomials $a_{i, \mathbf{j}}(n, \boldsymbol{\lambda})$, indexed by $(i, \mathbf{j}) \in \mathcal{S}$ and not all zero, with

$$
\sum_{(i, \mathbf{j}) \in \mathcal{S}} a_{i, \mathbf{j}}(n, \boldsymbol{\lambda})\,
F_t(n - i, \mathbf{k} - \mathbf{j}, \boldsymbol{\lambda}) = 0
$$

at every point of $D_t$ all of whose shifts by $\mathcal{S}$ lie in $D_t$; the coefficients are free of $\mathbf{k}$, which is what the name records. A structure set over which such a recurrence holds is called a **structure** for $F_t$.

**Definition (Wegschaider, Definitions 2.9 and 2.10).** For each factorial of the numerator a point of $\mathcal{S}$ maximizing $i a_p + \mathbf{j} \cdot \mathbf{b}_p$ is a **numerator boundary point** $(I_{\mathrm{num}, p}, \mathbf{J}_{\mathrm{num}, p})$, and for each factorial of the denominator a point *minimizing* $i u_q + \mathbf{j} \cdot \mathbf{v}_q$ is a **denominator boundary point** $(I_{\mathrm{den}, q}, \mathbf{J}_{\mathrm{den}, q})$; they are the extremal points of linear functions on $\mathcal{S}$, so they lie on the boundary of its convex hull, and there may be several for one index. The two directions are what make the exponents of the numerator factorials nonnegative and those of the denominator factorials nonpositive, so that $P_{t, \mathcal{S}}$ below is a polynomial. The **associated polynomial** of $t$ and $\mathcal{S}$ is

$$
P_{t, \mathcal{S}} = \sum_{(i, \mathbf{j}) \in \mathcal{S}} a_{i, \mathbf{j}}(n)\, P(n - i, \mathbf{k} - \mathbf{j})\,
x_0^{\,\tilde{i} - i} x_1^{\,\tilde{j}_1 - j_1} \cdots x_r^{\,\tilde{j}_r - j_r}\,
\frac{\prod_{p} \bigl(a_p n + \mathbf{b}_p \cdot \mathbf{k} + c_p - I_{\mathrm{num}, p} a_p - \mathbf{J}_{\mathrm{num}, p} \cdot \mathbf{b}_p\bigr)^{\overline{(I_{\mathrm{num}, p} - i) a_p + (\mathbf{J}_{\mathrm{num}, p} - \mathbf{j}) \cdot \mathbf{b}_p}}}
{\prod_{q} \bigl(u_q n + \mathbf{v}_q \cdot \mathbf{k} + w_q - I_{\mathrm{den}, q} u_q - \mathbf{J}_{\mathrm{den}, q} \cdot \mathbf{v}_q\bigr)^{\overline{(I_{\mathrm{den}, q} - i) u_q + (\mathbf{J}_{\mathrm{den}, q} - \mathbf{j}) \cdot \mathbf{v}_q}}},
$$

where $\tilde{i} = \max_{(i, \mathbf{j}) \in \mathcal{S}} i$ and $\tilde{j}_s = \max_{(i, \mathbf{j}) \in \mathcal{S}} j_s$ and the exponents are rising factorials.

## Remarks

The source's claims beyond the statement above. Theorem 2.11 of the thesis (Section 2.3) reads: for a proper hypergeometric term $t$ and a structure set $\mathcal{S}$ for $t$, "the rational equation $\sum_{(i,j)\in S} a_{i,j}(n) R_{t,i,j} = 0$ is equivalent to the polynomial equation $P_{t,S} = 0$", where $R_{t, i, \mathbf{j}}$ is the ratio of the shifted term to the term. Of the transformation behind it the thesis says, in the same section: "In order to transform the rational equation into a polynomial equation we have to multiply with a common denominator of the $R_{t,i,j}$. Furthermore we cancel common numerator factors."

## Depends on

- [Proper hypergeometric terms](../wilf-zeilberger-creative-telescoping/proper-hypergeometric-term.md)

## Proof depends on

None.

## Sources

- K. Wegschaider, *Computer Generated Proofs of Binomial Multi-Sum Identities*, Diploma Thesis, RISC, Johannes Kepler University Linz, May 1997, [PDF](http://www.risc.uni-linz.ac.at/people/ppaule/theses/msc_wegschaider.pdf), Section 2.2 (Definition 2.1, the proper hypergeometric term; Definitions 2.6 and 2.7, structure sets and $\mathbf{k}$-free recurrences) and Section 2.3 (Definitions 2.9 and 2.10, the boundary points and the associated polynomial (2.13), and Theorem 2.11).
