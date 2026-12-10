# The dual of a Banach quotient is the annihilator

Let $X$ be a real or complex Banach space and $M\subseteq X$ a closed linear
subspace. Give $X/M$ the quotient norm and write $q(x)=x+M$. The continuous
duals have their operator norms, and the annihilator
$M^\perp=\{f\in X^*: f|_M=0\}$ has the norm inherited from $X^*$.
The pullback along $q$ is a surjective linear isometry

$$
q^*:(X/M)^*\longrightarrow M^\perp,\qquad q^*g=g\circ q.
$$

Its inverse takes $f\in M^\perp$ to the functional $x+M\mapsto f(x)$.

## Proof sketch

The quotient map is linear, surjective, and contractive. Thus $g\circ q$
is continuous and vanishes on $M$, with $\|g\circ q\|\leq\|g\|$.
For $f\in M^\perp$, the value $f(x)$ is independent of the representative
of $x+M$, so it defines a linear functional $\bar f$. For every $m\in M$,

$$
|\bar f(x+M)|=|f(x-m)|\leq\|f\|\,\|x-m\|.
$$

Taking the infimum gives $|\bar f(x+M)|\leq\|f\|\,\|x+M\|$, so $\bar f$
is continuous with $\|\bar f\|\leq\|f\|$. Surjectivity of $q$ makes
$f\mapsto\bar f$ inverse to $g\mapsto g\circ q$. Applying both norm bounds
to these inverse maps proves preservation of the norm. No choice of a
complement or a norm-minimizing representative is needed.

## Depends on

- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md)
- [Topological annihilator](topological-annihilator.md)

## Proof depends on

- [Quotient seminorm equals distance to the subspace](../hahn-banach-theorem/norm-mk-ql-apply.md)

## Sources

- University College London, Mathematics 3103 (Functional Analysis), 2009–2010,
  Term 2, [Handout 6, *The Hahn–Banach theorem and duality of Banach spaces*](https://www.homepages.ucl.ac.uk/~ucahad0/2010/3103_handout_6.pdf#page=7),
  Theorem 6.10(b), pp. 7–8, equations (6.20)–(6.27), for the literal pullback,
  the inverse on cosets, and the operator-norm estimates.
