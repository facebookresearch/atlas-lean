# Miller updates that land at infinity

**Lemma (answers Galbraith, Exercise 26.3.6; derived from Exercise 26.3.5 and Algorithm 29, lines 6 and 10).** Let $E$ be a Weierstrass elliptic curve over a field $k$ with affine coordinates $(x,y)$ and identity $O$. Fix $P\in E(k)$ and an integer $j\ge1$ such that $T=[j]P\ne O$. For each integer $a\ge1$, let $f_{a,P}$ be the Miller function with divisor $a(P)-([a]P)-(a-1)(O)$. For $A,B\in E(k)$, let $G_{A,B}$ be the line function in the Miller addition formula, with divisor $(A)+(B)-(A+B)-(O)$. Let $v_T$ be the vertical line function through $T$, with divisor $(T)+(-T)-2(O)$. Normalize these functions to have leading Laurent coefficient $1$ in the same local parameter $x/y$ at $O$.

- If $[2]T=O$, then $G_{T,T}=v_T$ and $f_{2j,P}=f_{j,P}^2v_T$.
- If $T+P=O$, then $G_{T,P}=v_T$ and $f_{j+1,P}=f_{j,P}v_T$.

For any divisor $D$ supported at $k$-rational points where both $f_{j,P}$ and $v_T$ are regular and nonzero, the respective identities give $f_{2j,P}(D)=f_{j,P}(D)^2v_T(D)$ and $f_{j+1,P}(D)=f_{j,P}(D)v_T(D)$.

**Proof.** If $[2]T=O$, then $T=-T$, so $G_{T,T}$ has divisor $(T)+(-T)-2(O)$. If $T+P=O$, then $P=-T$, so $G_{T,P}$ has the same divisor. In either case the line function divided by $v_T$ has divisor zero and is therefore constant; their common normalization makes that constant $1$.

The addition formula gives $f_{2j,P}=f_{j,P}^2G_{T,T}$ and $f_{j+1,P}=f_{j,P}f_{1,P}G_{T,P}$. The divisor of $f_{1,P}$ is zero and its leading coefficient at $O$ is $1$, so $f_{1,P}=1$. Substitution proves the two function identities. Under the stated support condition, evaluation at $D$ is multiplicative, giving the two evaluation identities.

## Depends on

- [Miller functions](miller-functions.md)
- [Evaluation of a divisor against a function](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/evaluation-of-curve-divisors/eval.md)

## Proof depends on

- [Addition formula for Miller functions](miller-function-addition-formula.md)

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; extended and corrected version 2.0, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/main.pdf>, §26.3.1, Definition 26.3.4 and Exercise 26.3.5; p. 578, Algorithm 29, lines 6 and 10, and Exercise 26.3.6.
