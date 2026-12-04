# The differential of a map

Let $R$ be a commutative ring object in a topos in which $2$ is invertible, let $V$ be a finite-dimensional
vector space, $M\subseteq V$ a formally open subset ($x\in M$ implies $x+D_k(V)\subseteq M$ for all $k$),
and $W$ a Kock–Lawvere vector space. For a map $f:M\to W$ and $x\in M$ there is a unique linear map
$df(x;-):V\to W$, the **differential** of $f$ at $x$, such that

$$
f(x+v)=f(x)+df(x;v)\qquad\text{for all }v\in D(V).
$$

For an arbitrary $v\in V$, the **directional derivative** $df(x;v)\in W$ is characterized by
$f(x+d\cdot v)=f(x)+d\cdot df(x;v)$ for all $d\in D$. Iterating, $d^2f(x;u,v)$ is the directional
derivative of $x\mapsto df(x;v)$ in the direction $u$; it is bilinear in $(u,v)$, and so on for
higher differentials $d^kf(x;u_1,\dots,u_k)$. If $f:V\to W$ is linear then $df(x;v)=f(v)$.

## Depends on

- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)
- [Infinitesimal spaces of a finite-dimensional vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/infinitesimal-spaces-of-a-vector-space.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §1.4, the definition of formally open subsets, "Directional derivative, and
  differentials", and Proposition 1.4.8. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
