# Equivalence of PIND and LIND over BASIC

Over Buss's open base theory $\mathrm{BASIC}$, for every integer $i \ge 1$, polynomial induction ($\Sigma^b_i\text{-}\mathrm{PIND}$), its dual ($\Pi^b_i\text{-}\mathrm{PIND}$), and length induction ($\Sigma^b_i\text{-}\mathrm{LIND}$ and $\Pi^b_i\text{-}\mathrm{LIND}$) are pairwise equivalent.

Let $\mathrm{BASIC}$ be Buss's finite set of open defining axioms for $L_2 = \{0, S, +, \cdot, |x|, \lfloor x/2 \rfloor, \#, \le\}$, and let $\mathrm{PIND}$ and $\mathrm{LIND}$ be the polynomial-induction and length-induction schemes:

$$
\mathrm{PIND}(\varphi):\quad \varphi(0) \wedge \forall x\,(\varphi(\lfloor x/2 \rfloor) \to \varphi(x)) \to \forall x\, \varphi(x),
$$

$$
\mathrm{LIND}(\varphi):\quad \varphi(0) \wedge \forall x\,(\varphi(x) \to \varphi(x+1)) \to \forall x\, \varphi(|x|).
$$

**Theorem (Buss).** For every integer $i \ge 1$, the following theories over $\mathrm{BASIC}$ have the same theorems (all coinciding with $S^i_2$):

$$
\mathrm{BASIC} + \Sigma^b_i\text{-}\mathrm{PIND} \equiv \mathrm{BASIC} + \Pi^b_i\text{-}\mathrm{PIND} \equiv \mathrm{BASIC} + \Sigma^b_i\text{-}\mathrm{LIND} \equiv \mathrm{BASIC} + \Pi^b_i\text{-}\mathrm{LIND}.
$$

The hypothesis $i \ge 1$ is assumed so that bit-prefix extraction and $\Sigma^b_i$-versus-$\Pi^b_i$ reversal stay within the corresponding bounded quantifier class.

**Proof sketch.** Given $\Sigma^b_i\text{-}\mathrm{LIND}$, derive $\Sigma^b_i\text{-}\mathrm{PIND}$ for $\varphi(a)$ by applying $\mathrm{LIND}$ to the $\Sigma^b_i$-formula $\psi(y) := \varphi(\lfloor a / 2^{|a| \dot{-} y} \rfloor)$ up to $y = |a|$. Conversely, given $\Sigma^b_i\text{-}\mathrm{PIND}$ and $\mathrm{BASIC}$, apply $\mathrm{PIND}$ to $\theta(z) := \varphi(|z|)$: since $|\lfloor z/2 \rfloor| = |z| - 1$ for $z > 0$, the step $\varphi(|\lfloor z/2 \rfloor|) \to \varphi(|z|)$ follows directly from $\forall y\,(\varphi(y) \to \varphi(y+1))$, yielding $\varphi(|x|)$. For $\Pi^b_i\text{-}\mathrm{LIND}$ from $\Sigma^b_i\text{-}\mathrm{LIND}$, apply $\Sigma^b_i\text{-}\mathrm{LIND}$ to the reversed formula $\neg \psi(|a| \dot{-} y)$ (which is $\Sigma^b_i$ when $\psi \in \Pi^b_i$).

## Depends on

- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)

## Proof depends on

- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)

## Sources

- S. R. Buss, *Bounded Arithmetic*, Bibliopolis, Naples, 1986, [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/bussbook/](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/bussbook/) (Chapter 2, Theorems 2.4 and 2.5: equivalence of $\Sigma^b_i$-PIND, $\Pi^b_i$-PIND, $\Sigma^b_i$-LIND, and $\Pi^b_i$-LIND for $i \ge 1$).
- J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge University Press, 1995, [doi:10.1017/CBO9780511529948](https://doi.org/10.1017/CBO9780511529948) (Section 5.2, Lemma 5.2.3 and Theorem 5.2.4).
