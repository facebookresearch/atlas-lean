# Interpretations of a first-order language in a topos

Let $L$ be a many-sorted first-order language and $\mathcal E$ an elementary topos. An
**interpretation** $M$ of $L$ in $\mathcal E$ assigns an object $X^{(M)}$ to each sort $X$, a subobject
$R^{(M)}\subseteq X_1^{(M)}\times\dots\times X_n^{(M)}$ to each relation symbol
$R\subseteq X_1\times\dots\times X_n$, an arrow $f^{(M)}:X_1^{(M)}\times\dots\times X_n^{(M)}\to Y^{(M)}$
to each function symbol $f:X_1\times\dots\times X_n\to Y$, and a global element $c^{(M)}:1\to X^{(M)}$
to each constant $c$ of sort $X$.

**Terms and formulas in a context.** A **context** is a finite list $\vec x=(x_1,\dots,x_n)$ of
distinct variables, $x_i$ of sort $X_i$, with object $\vec X^{(M)}=X_1^{(M)}\times\dots\times X_n^{(M)}$;
the object of the empty context is $1$. A term $t$ of sort $Y$ whose variables are in $\vec x$ is
interpreted, by induction on $t$, as an arrow $t^M:\vec X^{(M)}\to Y^{(M)}$: the variable $x_i$ as the
$i$th projection, a constant $c$ as $c^{(M)}$ composed with $\vec X^{(M)}\to1$, and $f(t_1,\dots,t_k)$
as $f^{(M)}\circ\langle t_1^M,\dots,t_k^M\rangle$. A formula $\varphi$ whose free variables are in
$\vec x$ is interpreted, by induction on $\varphi$, as a subobject
$\{\vec x\mid\varphi\}^M\subseteq\vec X^{(M)}$: the equation $t=t'$ as the equalizer of $t^M$ and
$t'^M$; $R(t_1,\dots,t_k)$ as the pullback of $R^{(M)}$ along $\langle t_1^M,\dots,t_k^M\rangle$; $\top$
and $\bot$ as the top and bottom subobjects; $\wedge$, $\vee$, $\Rightarrow$ and $\neg$ by the Heyting
algebra operations of $\mathrm{Sub}(\vec X^{(M)})$; and, for a variable $x$ of sort $X$ not in
$\vec x$, $\forall x\in X\,\varphi$ and $\exists x\in X\,\varphi$ as $\forall_\pi$ and $\exists_\pi$ of
$\{(\vec x,x)\mid\varphi\}^M$ along the projection $\pi:\vec X^{(M)}\times X^{(M)}\to\vec X^{(M)}$. If instead
the bound variable $x$ is the variable $x_i$ of $\vec x$, then $x_i$ is not free in $\forall x\in X\,\varphi$ or
$\exists x\in X\,\varphi$, and their interpretations in $\vec x$ are the pullbacks, along the projection
$\vec X^{(M)}\to\prod_{j\neq i}X_j^{(M)}$ that omits the $i$th factor, of their interpretations in the
context obtained from $\vec x$ by removing $x_i$, which the previous clause defines.

**Validity.** A formula $\varphi$ is **valid** in $M$ if $\{\vec x\mid\varphi\}^M$ is the whole of
$\vec X^{(M)}$ for every context $\vec x$ containing the free variables of $\varphi$. It is enough to test
the context of exactly these free variables; for a sentence this is the empty context, in which the
sentence is interpreted as a subobject of $1$. No sort is assumed to be interpreted by an inhabited
object, and the context matters: in a context containing a variable whose sort is interpreted by an
initial object, every formula is interpreted as the whole context object, valid or not.

## Depends on

- [Many-sorted first-order languages, terms and formulas](many-sorted-first-order-language.md)
- [Elementary topos](../../elementary-toposes/is-topos.md)
- [Subobject lattices in a topos are Heyting algebras](../generalized-elements-and-satisfaction/heyting-algebra-of-subobjects.md)
- [Quantifiers as adjoints to pullback](../generalized-elements-and-satisfaction/quantifiers-as-adjoints.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*,
  Universitext, Springer, 1992, [doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0), §X.2, the definition of an interpretation in a topos, (1)–(6),
  and validity in an interpretation, with the remark that a minimal list of variables suffices;
  §X.1, (3), by which enlarging the list of variables pulls the interpretation back along the
  projection, the remark after it on empty sorts, and (4) with the convention for closed formulas.
