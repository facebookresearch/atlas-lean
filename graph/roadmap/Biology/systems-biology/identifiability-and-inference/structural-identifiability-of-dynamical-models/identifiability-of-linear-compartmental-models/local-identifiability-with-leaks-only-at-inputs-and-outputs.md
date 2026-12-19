# Local identifiability with leaks only at inputs and outputs

**Corollary (Bortner and Meshkat, Corollary 5.11).** Let $G=(V,E)$ be a finite simple loopless directed graph with input set $\mathrm{In}\subseteq V$ and output set $\mathrm{Out}=\{o\}\subseteq V$. Assume $G$ is output-connectable: every vertex can reach $o$ by a directed path, allowing the length-zero path at $o$. Put $L=\mathrm{In}\cup\mathrm{Out}$.

For the linear compartmental model, let $x_i$ be the state and $u_i$ the input at vertex $i$, with $u_i=0$ for $i\notin\mathrm{In}$. The dynamics and measured output are $\dot x=Ax+u$ and $y=x_o$. The off-diagonal entry $a_{ji}$ of $A$ is the transfer rate on $i\to j$ and is zero if that edge is absent. The diagonal entry $a_{ii}$ is the negative sum of the outgoing transfer rates and the leak rate at $i$. Removing a leak sets that leak rate to zero. Thus the model with retained leaks $L$ is parametrized by $\Lambda_L$, the subspace in all-leaks coordinates on which $a_{ii}=-\sum_{j\in V,\,j\ne i}a_{ji}$ for $i\notin L$.

Let $D=d/dt$, and let $I$ be the identity matrix of size $n=|V|$. Use the monic input–output equation

$$
\det(DI-A)y=\sum_{i\in\mathrm{In}}\bigl[\operatorname{adj}(DI-A)\bigr]_{oi}u_i,
$$

where $\operatorname{adj}$ is the matrix adjugate. In the all-leaks matrix coordinates, the polynomial coefficient map $c_V:\mathbb R^{|V|+|E|}\to\mathbb R^{n(1+|\mathrm{In}|)}$ lists the coefficients of $s^0$ through $s^{n-1}$ in $\det(sI-A)$ and in each indicated adjugate entry, in a fixed order and including zeros. Here $s$ is a polynomial indeterminate; the leading coefficient of the determinant is $1$ and is omitted. The retained-leaks coefficient map is $c_L=c_V|_{\Lambda_L}$.

Image dimension means the dimension of the Zariski closure of the image, equivalently the generic rank of the Jacobian. The retained-leaks model is generically locally identifiable if the fiber of $c_L$ through a generic parameter point is finite, equivalently if its image dimension is the full parameter dimension $|E|+|L|$. Then the model with leaks exactly at $L$ is generically locally identifiable if and only if

$$
\dim\bigl(\operatorname{im} c_V\bigr)=|E|+|\mathrm{In}\cup\mathrm{Out}|.
$$

The source obtains the equivalence by combining Theorems 5.2 and 5.8.

## Depends on

- [Parameter subspace for retained compartmental leaks](parameter-subspace-for-retained-compartmental-leaks.md)

## Sources

- Cashous Bortner and Nicolette Meshkat, *Identifiable paths and cycles in linear compartmental models*, arXiv:2010.07203v2 (2021), Section 5, Corollary 5.11, p. 33. <https://arxiv.org/abs/2010.07203v2>
