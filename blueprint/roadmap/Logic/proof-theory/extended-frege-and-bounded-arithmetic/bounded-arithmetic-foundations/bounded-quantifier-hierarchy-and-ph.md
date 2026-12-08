# Bounded quantifier hierarchy and the polynomial hierarchy

In the standard structure $\mathbb{N}$ of Buss's language $L_2$, the predicates definable by $\Sigma^b_i$-formulas (respectively $\Pi^b_i$-formulas) coincide exactly with the complexity classes $\Sigma^p_i$ (respectively $\Pi^p_i$) for every integer $i \ge 1$.

Let $L_2 = \{0, S, +, \cdot, |x|, \lfloor x/2 \rfloor, \#, \le\}$ be Buss's language of bounded arithmetic, where $|x| = \lceil \log_2(x+1) \rceil$ and $x \# y = 2^{|x| \cdot |y|}$, and let $\Sigma^b_i$ and $\Pi^b_i$ ($i \ge 0$) denote Buss's bounded formula classes counting alternations of bounded quantifiers $(\exists y \le t)$ and $(\forall y \le t)$ while ignoring sharply bounded quantifiers $(\exists y \le |t|)$ and $(\forall y \le |t|)$.

**Theorem (Wrathall; Stockmeyer; Buss).** For every integer $i \ge 1$ and every arity $k \ge 1$, a $k$-ary relation $R \subseteq \mathbb{N}^k$ is definable in $\mathbb{N}$ by a $\Sigma^b_i$-formula (respectively $\Pi^b_i$-formula) of $L_2$ if and only if the set of binary encodings of tuples in $R$ belongs to $\Sigma^p_i$ (respectively $\Pi^p_i$). Consequently, the relations definable in $\mathbb{N}$ by bounded $L_2$-formulas are precisely the relations in the polynomial hierarchy $\mathrm{PH} = \bigcup_{i \ge 1} \Sigma^p_i$.

**Proof sketch.** Every term $t(\bar{x})$ of $L_2$ has binary length bounded by a polynomial in $|\bar{x}|$, so each bounded quantifier ranges over strings of polynomial length and each sharply bounded quantifier ranges over $O(\mathrm{poly}(|\bar{x}|))$ values, evaluable by a polynomial-time loop; induction on $i$ places every $\Sigma^b_i$-definable relation in $\Sigma^p_i$. Conversely, polynomial-time Turing machine computations of length $p(|\bar{x}|)$ are arithmetized by $\Sigma^b_1$-formulas (using $x \# y$ to bound computation transcripts and sharply bounded quantifiers to verify local transitions), and prefixing $i-1$ alternating polynomial-length quantifiers yields $\Sigma^b_i$-definitions for all of $\Sigma^p_i$.

## Depends on

- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)

## Proof depends on

- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)

## Sources

- S. R. Buss, *Bounded Arithmetic*, Studies in Proof Theory, Bibliopolis, Naples, 1986, [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/bussbook/](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/bussbook/) (Chapter 1, Section 1.3 and Chapter 2: $\Sigma^b_i$ and $\Pi^b_i$ define $\Sigma^p_i$ and $\Pi^p_i$).
- J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge University Press, 1995, [doi:10.1017/CBO9780511529948](https://doi.org/10.1017/CBO9780511529948) (Chapter 3, Theorem 3.2.2).
- C. Wrathall, "Complete sets and the polynomial-time hierarchy", *Theoretical Computer Science* 3(1):23–33, 1976, [doi:10.1016/0304-3975(76)90062-1](https://doi.org/10.1016/0304-3975(76)90062-1) (Section 3: alternating bounded-quantifier characterization of $\Sigma^p_i$).
