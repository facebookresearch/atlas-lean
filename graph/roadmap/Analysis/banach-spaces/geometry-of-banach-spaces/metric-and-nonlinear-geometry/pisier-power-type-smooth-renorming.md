# Pisier’s power-type smooth renorming theorem

**Theorem (Pisier, as stated by Naor, §4, p. 24, citing [162]).** Let $(X,\|\cdot\|)$ be a real Banach space. A norm $N$ on $X$ is equivalent to $\|\cdot\|$ if there are $a,b>0$ such that $a\|x\|\le N(x)\le b\|x\|$ for every $x\in X$. The space admits an equivalent uniformly smooth norm if and only if it admits an equivalent norm whose modulus of uniform smoothness is of power type $p$ for some $1<p\le 2$.

Here $N$ is uniformly smooth if

$$
\frac{N(x+\tau y)+N(x-\tau y)-2}{2\tau}\longrightarrow 0\qquad\text{as }\tau\downarrow 0
$$

uniformly over all $x,y\in X$ with $N(x)=N(y)=1$.

## Depends on

- [Modulus of uniform smoothness of power type](power-type-uniform-smoothness.md)

## Sources

- A. Naor, *An introduction to the Ribe program*, Jpn. J. Math. 7 (2012), 167–233, [arXiv:1205.5993, §4, p. 24, equation (42) and the paragraph stating Pisier’s renorming theorem, citing [162]](https://arxiv.org/pdf/1205.5993#page=24).
