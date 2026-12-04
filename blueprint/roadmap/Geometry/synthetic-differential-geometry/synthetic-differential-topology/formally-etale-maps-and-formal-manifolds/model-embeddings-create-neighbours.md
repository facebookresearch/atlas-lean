# Model embeddings create the coordinate neighbour relation

Let $\mathcal E$ be cartesian closed with finite limits, let $k$ be an external
commutative ring, and let $R$ be a commutative $k$-algebra object. Suppose
$c:U\rightarrowtail R^n$ is a model embedding. For $r\geq0$, put
$U_{r,c}=(c\times c)^{-1}(C_{r,n})\rightarrowtail U\times U$.
Then $c$ creates $C_{r,n}$ from $U_{r,c}$: the square

$$
\begin{array}{ccc}
U_{r,c}&\xrightarrow{c\times c}&C_{r,n}\\
p_1\downarrow&&\downarrow p_1\\
U&\xrightarrow{c}&R^n
\end{array}
$$

is a pullback. This needs only the restriction-square condition for
$0:1\to D_r(n)$, which formal étaleness supplies through its truncated
polynomial Weil spectrum. No KL axiom is used in this theorem. For $n=0$
use $D_r(0)=1$.

## Proof sketch

The coordinate relation is parameterized by $(x,d)\mapsto(x,x+d)$ on
$R^n\times D_r(n)$. Formal étaleness of $c$, with parameter object $U$,
uniquely lifts $(u,d)\mapsto c(u)+d$ to $U$, fixing $u$ at $d=0$.
This constructs the inverse of the comparison
$U_{r,c}\to U\times D_r(n)$ and proves the creation square.

## Depends on

- [Model objects](model-object.md)
- [Coordinate neighbour relations](coordinate-neighbour-relation.md)
- [Creation of a binary relation by a map](relation-creation.md)

## Proof depends on

- [The Weil spectrum of a total-degree truncated polynomial algebra](truncated-polynomial-weil-spectrum.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, Lemma I.17.2 and its parameterized lifting
  proof. Its use of formal étaleness is solely the zero-point restriction
  square for $D_r(n)$; polynomial expansion is not used.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
