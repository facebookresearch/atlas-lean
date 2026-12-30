# The heap-table translation preserves Π⁰₁ arithmetic truth

Let $A=\forall x\,B$ be a formula of first-order arithmetic with equality, zero $0$, successor $s$, addition $+$, multiplication $\times$, and order $\le$, in which every quantifier of $B$ is bounded. A bound $Qy\le t$ restricts $Q\in\{\forall,\exists\}$ to the natural numbers at most the value of $t$, and $t$ does not contain $y$. Interpret arithmetic in the standard model on $\mathbb N=\{0,1,\ldots\}$. The formula $A$ need not be closed.

Then $A$ is true under every arithmetic assignment if and only if its translation $A^{\square\circ}$, defined below, is valid in the standard finite-heap interpretation of $\mathrm{SL}_{\mathbb N}$. Validity on the heap side quantifies over every assignment to natural numbers and every finite partial heap, including the empty heap. The translation is effective.

## The translation

First put $B$ into the normal form $B'$ of Proposition 5.1: a prefix of bounded quantifiers and arithmetic bindings ending in a quantifier-free disjunctive normal form with no $+$, $\times$, or negated order atoms. A binding $\exists(y=t)C$ abbreviates $\exists y(y=t\land C)$, where $t$ does not contain $y$. Each bounded quantifier has a bound free of $+$ and $\times$, and each binding has a right-hand side $t+u$ or $t\times u$ with $t,u$ free of those operations. The normalization removes negated order atoms using $\neg(t\le u)\leftrightarrow(u\le t\land u\ne t)$ and replaces innermost arithmetic operations by fresh variables with bindings placed in scope before their use. Set $A^\square=\forall x\,B'$.

For a term $t$ in the heap language, write $[t]=s^3(t)$, where $s^k$ is $k$-fold successor and $\bar i=s^i(0)$. For $i\in\{0,1,2\}$ let $E_i(a,t,u)$ be the table prefix at address $a$ with tag $i$ and operands $t,u$, and let $O(a,v)$ assert that the fourth cell stores the shifted output $v$:

$$
E_i(a,t,u)=(a\hookrightarrow\bar i)\land(s(a)\hookrightarrow[t])\land(s^2(a)\hookrightarrow[u]),\qquad O(a,v)=(s^3(a)\hookrightarrow[v]).
$$

The table condition $H$ is the conjunction of the following six sentences, with consecutive quantified variables denoting consecutive quantifiers:

$$
\begin{aligned}
&\forall a y\,(E_0(a,0,y)\to O(a,y)),\\
&\forall a x y\,(E_0(a,s(x),y)\to\exists b z\,(E_0(b,x,y)\land O(b,z)\land O(a,s(z)))),\\
&\forall a y\,(E_1(a,0,y)\to O(a,0)),\\
&\forall a x y\,(E_1(a,s(x),y)\to\exists b z c w\,(E_1(b,x,y)\land O(b,z)\land E_0(c,z,y)\land O(c,w)\land O(a,w))),\\
&\forall a x y\,(E_2(a,s(x),y)\to\exists z b\,(y=s(z)\land E_2(b,x,z))),\\
&\forall a x y\,(E_2(a,s(x),y)\to\exists b\,E_2(b,x,y)).
\end{aligned}
$$

Define $\mathrm{Add}(t,u,v)=\forall a(E_0(a,t,u)\to O(a,v))$, $\mathrm{Mult}(t,u,v)=\forall a(E_1(a,t,u)\to O(a,v))$, and $\mathrm{Ineq}(t,u)=\exists a\,E_2(a,t,u)$, using a fresh bound address variable $a$ in each expansion. In a quantifier-free normal-form matrix, the translation leaves equality literals and Boolean connectives unchanged and replaces each order atom $t\le u$ by $H\to(\neg\mathrm{Ineq}(u,t)\lor t=u)$. For a normal-form body $C$, the prefix clauses are

$$
\begin{aligned}
(\forall y\le t\,C)^\circ &= H\to\forall y\,(\neg\mathrm{Ineq}(y,t)\lor C^\circ),\\
(\exists y\le t\,C)^\circ &= H\to(\neg\mathrm{Ineq}(t,t)\lor\exists y\,(\mathrm{Ineq}(y,t)\land C^\circ)),\\
(\exists(y=t+u)C)^\circ &= H\to\exists y\,(\mathrm{Add}(t,u,y)\land C^\circ),\\
(\exists(y=t\times u)C)^\circ &= H\to\exists y\,(\mathrm{Mult}(t,u,y)\land C^\circ).
\end{aligned}
$$

Finally, $A^{\square\circ}=\forall x\,(B')^\circ$.

## Proof sketch

The table condition enforces correctness of existing entries, not totality. In particular, an addition or multiplication lookup holds vacuously when no matching prefix exists. For each fixed assignment and value of the leading universal variable, a sufficiently large simple table heap makes the translated matrix agree with the arithmetic matrix. Conversely, truth on that simple heap implies truth on every finite heap: table correctness handles the entries that are present, and the guards handle missing entries. In the bounded existential clause, a diagonal order entry for the bound forces all the order entries needed up to that bound. The simple heap can depend on the value of the leading variable; the proof does not require one finite heap to encode all of arithmetic.

## Depends on

- [Separation logic with points-to, zero and successor](points-to-zero-successor-fragment.md)

## Proof depends on

- Bounded normal-form equivalence in Proposition 5.1.
- Correctness on sufficiently large simple table heaps and transfer to all heaps in Lemmas 4.13–4.15.

## Sources

- Sohei Ito and Makoto Tatsuta, *Encoding Peano Arithmetic in a Minimal Fragment of Separation Logic*, Logical Methods in Computer Science 22(2), Article 22, 2026, <https://doi.org/10.46298/lmcs-22(2:22)2026>. Section 2; Definitions 4.1, 4.2 and 4.4; Lemma 4.3 and Lemmas 4.13–4.15; Proposition 5.1, Definition 5.2 and Theorem 5.4.
