# Sipser lower bound for opposite alternation

This page asks how well depth-$d$ circuits of subexponential size can approximate the depth-$d$ balanced Sipser function on uniformly random inputs. It considers circuits whose top gate is of the other type than the top gate of the Sipser function.

**Circuits.** Circuits have unbounded fan-in AND and OR gates and may be taken alternating (every root-to-leaf path alternates between AND and OR gates) and layered (all root-to-gate paths to a given gate have the same length), at a negligible cost in size; the size of a circuit is its number of gates and its depth is the length of its longest root-to-leaf path.

**Alternation pattern.** The top gate of a circuit is its output gate (the root). Two alternating circuits have opposite alternation patterns when the top gate of one is an OR gate and the top gate of the other is an AND gate.

**Balanced Sipser function.** For an integer parameter $m$, $\mathsf{Sipser}_d$ is a read-once monotone formula in which every leaf is at depth $d$, every root-to-leaf path alternates between AND and OR gates, the gates adjacent to the inputs are AND gates (so the root is OR for even $d$ and AND for odd $d$), and all gates at the same depth $k$ have the same fan-in $w_k$. The bottom fan-in is $w_{d-1}=m$, and the middle fan-ins are $w_k=w=\lfloor m2^m/\log e\rfloor$ for $1\le k\le d-2$. With $p=2^{-m}$, $q=2^{-m/2}$ and $\lambda=(\log w)^{3/2}/w^{5/4}$, put

$$
t_{d-1}=\frac{p-\lambda}{q},\qquad t_{k-1}=\frac{(1-t_k)^{qw}-\lambda}{q}\quad(k=d-1,\dots,2);
$$

the top fan-in $w_0$ is the least integer such that $(1-t_1)^{qw_0}\le\frac12$. The number of variables is $n=\prod_{k=0}^{d-1}w_k$. Logarithms are to base $2$.

**Theorem.** There is an absolute constant $c>0$ such that for $2\le d\le c\sqrt{\log n}/\log\log n$, all depth-$d$ circuits $C$ over $\{0,1\}^n$ of size at most $S=2^{n^{1/(6(d-1))}}$ that have the opposite alternation pattern to $\mathsf{Sipser}_d$ (top gate OR where $\mathsf{Sipser}_d$ has AND, and vice versa) agree with $\mathsf{Sipser}_d$ on at most

$$
\left(\tfrac12+n^{-\Omega(1/d)}\right)\cdot 2^n
$$

inputs.

## Expansion

The choice of $w_0$ makes $\mathsf{Sipser}_d$ essentially balanced under the uniform distribution. The proof replaces random restrictions by *random projections*: variables are grouped into blocks $x_{a,1},\dots,x_{a,\ell}$, a restriction $\rho$ is applied, and every surviving variable of block $a$ is identified with one new variable $y_a$. The source's own projection switching lemma, an analogue of [Håstad's switching lemma](hastad-s-switching-lemma.md) for projections, shows that the approximating circuit collapses under a carefully chosen adaptive sequence of random projections, while $\mathsf{Sipser}_d$ retains its structure. Because $\mathsf{Sipser}_d$ is monotone, its correlation with some variable or constant is at least $1/2+\Omega(1/n)$, so the correlation bound cannot be improved much for this function.

## Depends on

None.

## Proof depends on

None.

## Sources

- Benjamin Rossman, Rocco A. Servedio and Li-Yang Tan, "An Average-Case Depth Hierarchy Theorem for Boolean Circuits", *56th IEEE Symposium on Foundations of Computer Science (FOCS 2015)*, 2015, https://doi.org/10.1109/FOCS.2015.67; numbering as in arXiv:1504.03398v1 (Section 1.2, second main lower bound).
