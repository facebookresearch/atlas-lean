# Geometric formulas and geometric theories

Let $L$ be a many-sorted first-order language. The **geometric formulas** of $L$ form the smallest
class of formulas of $L$ that contains the atomic formulas of $L$, together with $\top$ and
$\bot$, and that is closed under finite conjunction $\wedge$, finite disjunction $\vee$, and
existential quantification $\exists x$ over a variable $x$ of any sort. A **geometric sentence**
is a sentence of the form

$$
\forall x_1\cdots\forall x_n\,\bigl(\varphi(x_1,\dots,x_n)\Rightarrow\psi(x_1,\dots,x_n)\bigr)
$$

with $\varphi$ and $\psi$ geometric formulas whose free variables are among $x_1,\dots,x_n$
($n=0$ allowed). Taking $\psi=\bot$ or $\varphi=\top$ gives the geometric sentences
$\forall x_1\cdots\forall x_n\,\neg\varphi$ and $\forall x_1\cdots\forall x_n\,\psi$. A
**geometric theory** is a theory all of whose axioms are geometric sentences.

**Infinitary variant.** Allowing also disjunctions $\bigvee_{i\in I}\varphi_i$ of arbitrary, possibly
infinite, families of formulas in the same finitely many free variables gives the *infinitary*
geometric formulas, sentences and theories. Kock uses this notion and notes that it agrees with the
terminology of Johnstone's *Sketches of an Elephant*, Chapter D1.

**Examples.** In the language of commutative $k$-algebras over a commutative ring $k$, whose atomic
formulas are polynomial equations with coefficients in $k$, "$x$ is invertible",
$\exists y\,(x\cdot y=1)$, is a geometric formula, and "$x$ is nilpotent",
$\bigvee_{n\ge1}(x^n=0)$, is an infinitary geometric formula. The axioms of local rings,
$\neg(0=1)$ and $\forall x\,\bigl((x\text{ invertible})\vee(1-x\text{ invertible})\bigr)$, are
geometric sentences, and so is $\forall x\,\bigl((x\text{ invertible})\vee(x=0)\bigr)$; the sentence
$\forall x\,\bigl(\neg(x=0)\Rightarrow x\text{ invertible}\bigr)$ is not geometric.

## Depends on

- [Many-sorted first-order languages, terms and formulas](many-sorted-first-order-language.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*,
  Universitext, Springer, 1992, [doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0), §X.3, the definition (a)–(c) of geometric formulas,
  the axioms of the form (6), and geometric theories.
- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §II.9, (9.1)–(9.3) and the examples (9.5)–(9.7) and
  (9.10), and the Notes 2006 to Part II, note 4 (infinite disjunctions, and the agreement with
  Johnstone's *Sketches of an Elephant*, Chapter D1). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
