# Structure sets and the associated polynomial of a multivariate proper hypergeometric term

A structure set is the finite set of shifts an ansatz is allowed to use; the associated polynomial turns the ansatz's rational equation into a polynomial one, so that searching for a $\mathbf{k}$-free recurrence over a given structure set is solving a finite homogeneous linear system.

Let $t$ be a proper hypergeometric term in $n$ and $\mathbf{k} = (k_1, \dots, k_r)$, with additional parameters $\boldsymbol{\lambda}$, written as

$$
t(n, \mathbf{k}) = P(n, \mathbf{k})\,
\frac{\prod_{p=1}^{pp} (a_p n + \mathbf{b}_p \cdot \mathbf{k} + c_p)!}
{\prod_{q=1}^{qq} (u_q n + \mathbf{v}_q \cdot \mathbf{k} + w_q)!}\,
x_0^{n} x_1^{k_1} \cdots x_r^{k_r},
$$

with $P$ a polynomial and integer coefficients $a_p, \mathbf{b}_p, u_q, \mathbf{v}_q$, and let $F_t$ be the function it defines on its domain $D_t$, where $m = r + 1$.

**Definition (Wegschaider, Definition 2.6).** A **structure set** for $t$ is a finite nonempty set $\mathcal{S} \subset \mathbb{Z}^m$ of shifts, where $m$ is the number of hypergeometric variables.

**Definition (Wegschaider, Definition 2.7).** The term $F_t$ satisfies a **$\mathbf{k}$-free recurrence** over $\mathcal{S}$ when there are polynomials $a_{i, \mathbf{j}}(n, \boldsymbol{\lambda})$, indexed by $(i, \mathbf{j}) \in \mathcal{S}$ and not all zero, with

$$
\sum_{(i, \mathbf{j}) \in \mathcal{S}} a_{i, \mathbf{j}}(n, \boldsymbol{\lambda})\,
F_t(n - i, \mathbf{k} - \mathbf{j}, \boldsymbol{\lambda}) = 0
$$

at every point of $D_t$ all of whose shifts by $\mathcal{S}$ lie in $D_t$; the coefficients are free of $\mathbf{k}$, which is what the name records. A structure set over which such a recurrence holds is called a **structure** for $F_t$.

**Definition (Wegschaider, Definitions 2.9 and 2.10).** For each factorial of the numerator a point of $\mathcal{S}$ maximizing $i a_p + \mathbf{j} \cdot \mathbf{b}_p$ is a **numerator boundary point** $(I_{\mathrm{num}, p}, \mathbf{J}_{\mathrm{num}, p})$, and for each factorial of the denominator a point maximizing $i u_q + \mathbf{j} \cdot \mathbf{v}_q$ is a **denominator boundary point** $(I_{\mathrm{den}, q}, \mathbf{J}_{\mathrm{den}, q})$; they are the extremal points of linear functions on $\mathcal{S}$, so they lie on the boundary of its convex hull, and there may be several for one index. The **associated polynomial** of $t$ and $\mathcal{S}$ is

$$
P_{t, \mathcal{S}} = \sum_{(i, \mathbf{j}) \in \mathcal{S}} a_{i, \mathbf{j}}(n)\, P(n - i, \mathbf{k} - \mathbf{j})\,
\tilde{x}_0^{\,\tilde{i} - i} \tilde{x}_1^{\,\tilde{j}_1 - j_1} \cdots \tilde{x}_r^{\,\tilde{j}_r - j_r}\,
\frac{\prod_{p} \bigl(a_p n + \mathbf{b}_p \cdot \mathbf{k} + c_p - I_{\mathrm{num}, p} a_p - \mathbf{J}_{\mathrm{num}, p} \cdot \mathbf{b}_p\bigr)^{\overline{(I_{\mathrm{num}, p} - i) a_p + (\mathbf{J}_{\mathrm{num}, p} - \mathbf{j}) \cdot \mathbf{b}_p}}}
{\prod_{q} \bigl(u_q n + \mathbf{v}_q \cdot \mathbf{k} + w_q - I_{\mathrm{den}, q} u_q - \mathbf{J}_{\mathrm{den}, q} \cdot \mathbf{v}_q\bigr)^{\overline{(I_{\mathrm{den}, q} - i) u_q + (\mathbf{J}_{\mathrm{den}, q} - \mathbf{j}) \cdot \mathbf{v}_q}}},
$$

where $\tilde{i} = \max_{(i, \mathbf{j}) \in \mathcal{S}} i$ and $\tilde{j}_s = \max_{(i, \mathbf{j}) \in \mathcal{S}} j_s$, the $\tilde{x}_s$ are the $x_s$ with the parameters $\boldsymbol{\lambda}$ evaluated at the point the source fixes for them, and the exponents are rising factorials.

## Remarks

The source's claims beyond the statement above. Theorem 2.11 of the thesis reads: for a proper hypergeometric term $t$ and a structure set $\mathcal{S}$ for $t$, "the rational equation $\sum_{(i,j)\in S} a_{i,j}(n) R_{t,i,j} = 0$ is equivalent to the polynomial equation $P_{t,S} = 0$", where $R_{t, i, \mathbf{j}}$ is the ratio of the shifted term to the term. That is the reason the definitions above are the ones to make, and it is what the next paragraph describes; it is a result of its own and is not stated by this page.

Clearing denominators is what makes the search finite: $P_{t, \mathcal{S}} = 0$ is a polynomial identity in $\mathbf{k}$ whose coefficients are linear in the unknowns $a_{i, \mathbf{j}}(n)$, so equating the coefficients of the monomials in $\mathbf{k}$ gives a finite homogeneous linear system over the field of rational functions in $n$. Its nontrivial solutions are exactly the $\mathbf{k}$-free recurrences supported on $\mathcal{S}$, and the system's shape, the number of unknowns against the number of equations, is what the choice of $\mathcal{S}$ governs.

## Depends on

- [Proper hypergeometric terms](../wilf-zeilberger-creative-telescoping/proper-hypergeometric-term.md)

## Proof depends on

None.

## Sources

- K. Wegschaider, *Computer Generated Proofs of Binomial Multi-Sum Identities*, Diploma Thesis, RISC, Johannes Kepler University Linz, May 1997, [PDF](http://www.risc.uni-linz.ac.at/people/ppaule/theses/msc_wegschaider.pdf), Section 2.2 (proper hypergeometric terms and structure sets), Definitions 2.6 and 2.7, Definitions 2.9 and 2.10, and Theorem 2.11.
