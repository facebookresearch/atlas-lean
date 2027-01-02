# Derivations in concurrent separation logic

Take Brookes's rules for well-formed triples $\Gamma\vdash\{P\}c\{Q\}$.
Derivability is the least relation closed under the following schemes.
Every premise and conclusion must be well formed. Omit a common context
$\Gamma$ and use $F$ for free identifiers (union on several arguments),
$W(c)$ for freely written identifiers and $O(\Gamma)$ for those protected.
A local binder scopes over its body only. Substitutions avoid capture.
In each rule, saying $c$ takes $P$ to $Q$ denotes the judgement
$\Gamma\vdash\{P\}c\{Q\}$, not an assertion of semantic validity.

### Sequential commands

- `skip` preserves any assertion.
- For assignment, lookup and allocation, the target $x$ must lie outside
  $O(\Gamma)\cup F(\Gamma)$. In the primitive rules, all expressions and
  assertions used must be free of protected identifiers.
- Assignment $x:=e$ takes $P[e/x]$ to $P$.
- Lookup $x:=[e]$ takes $P[e'/x]\wedge(e\mapsto e')$ to
  $P\wedge(e\mapsto e')$ when $x\notin F(e,e')$.
- Allocation $x:=\mathrm{cons}(E)$ takes $\mathrm{emp}$ to $x\mapsto E$
  for a nonempty list $E=(e_0,\ldots,e_n)$ not mentioning $x$. This
  postcondition separates the cells $x+j\mapsto e_j$ for $0\le j\le n$.
- Update $[e]:=e'$ takes $e\mapsto{-}$ to $e\mapsto e'$; disposal of $e$
  takes $e\mapsto{-}$ to $\mathrm{emp}$. The dash existentially hides
  the cell value using a fresh identifier.
- Chain triples with matching intermediate assertion for sequencing. For a
  conditional with test $b$, require the same postcondition for both branches
  from $P\wedge b$ and $P\wedge\neg b$ respectively, and conclude from $P$.
  For a while loop with test $b$, a body taking $P\wedge b$ to $P$ gives
  a loop taking $P$ to $P\wedge\neg b$.
- If $c$ takes $P\wedge(x=e)$ to $Q$, then `local x = e in c` takes $P$
  to $Q$ when $x\notin F(e,P,Q)$ and neither $x$ nor any identifier in
  $F(e,P,Q)$ is protected.

### Concurrency and scope

- Combine triples $\{P_i\}c_i\{Q_i\}$ for $i=1,2$ into
  $\{P_1\ast P_2\}c_1\parallel c_2\{Q_1\ast Q_2\}$. In both orders
  $i\ne j$ require $F(P_i,Q_i)\cap W(c_j)=\varnothing$ and
  $F(c_i)\cap W(c_j)\subseteq O(\Gamma)$.

For a well-formed extension $\Gamma,r(X):R$ by a fresh resource with a
precise invariant, use the following declaration and critical-region rules.
The conclusions require $F(P,Q)\cap X=\varnothing$ in the region rule,
as do the premises in the declaration rule.

$$
\frac{\Gamma,r(X):R\vdash\{P\}c\{Q\}}
     {\Gamma\vdash\{P\ast R\}\ \mathbf{resource}\ r\ \mathbf{in}\ c\ \{Q\ast R\}}
$$

$$
\frac{\Gamma\vdash\{(P\ast R)\wedge b\}c\{Q\ast R\}}
     {\Gamma,r(X):R\vdash\{P\}\ \mathbf{with}\ r\ \mathbf{when}\ b\ \mathbf{do}\ c\ \{Q\}}
$$

- For either local binder, infer the triple for the original binder from
  that for a renamed binder and correspondingly renamed body, with the new
  name not free in the original body. The variable initializer is unchanged.
- Add a context $\Delta$ if the combined context is well formed,
  $W(c)\cap F(\Delta)=\varnothing$ and $F(P,c,Q)\cap O(\Delta)=\varnothing$.
  Drop $\Delta$ from $\Gamma,\Delta$ if all free resource names of $c$
  belong to $\Gamma$.

### Structural rules

- Strengthen a precondition and weaken a postcondition by entailment.
  Frame both with $\ast R$ when $F(R)$ avoids $W(c)\cup O(\Gamma)$.
- For two triples with the same command, combine both preconditions and
  both postconditions with ordinary conjunction, or both pairs with disjunction.
- The existential scheme binds $x$ in both assertions when $x\notin F(c)$.
- Erase assignments to a set $X$ disjoint from $F(P,Q)$ if each free
  occurrence of a member of $X$ in $c$ is in an assignment affecting only
  identifiers in $X$.

## Depends on

- [Action traces of parallel heap commands](command-traces.md)
- [Resource contexts and local validity](local-validity.md)
- [Empty-heap assertion](../../hoare-style-program-logics-and-verification-conditions/separation-logic/emp.md)
- [Points-to assertion](../../hoare-style-program-logics-and-verification-conditions/separation-logic/points-to.md)
- [Separating conjunction](../../hoare-style-program-logics-and-verification-conditions/separation-logic/star.md)
- [Conjunction of heap assertions](../../hoare-style-program-logics-and-verification-conditions/separation-logic/hand.md)
- [Entailment of heap assertions](../../hoare-style-program-logics-and-verification-conditions/separation-logic/entails.md)
- [Precise predicates](../../hoare-style-program-logics-and-verification-conditions/separation-logic-metatheory/abstract-separation-logic/precise-predicates.md)

## Proof depends on

None.

## Sources

- S. Brookes, [*A semantics for concurrent separation logic*](https://www.cs.cmu.edu/afs/cs.cmu.edu/user/brookes/www/papers/seplogicrevisedfinal.pdf),
  author copy from the author's CMU page, §§2–3 and §5,
  p. 24 (occurrences and renaming), §§7–8.1 (notation and contexts),
  §8.3, pp. 32–35 (rule schemes), §8.4, pp. 35–36 (auxiliary identifiers).
  Journal version: *Theoretical Computer Science* 375(1–3) (2007),
  pp. 227–270 (not read; unverified).
