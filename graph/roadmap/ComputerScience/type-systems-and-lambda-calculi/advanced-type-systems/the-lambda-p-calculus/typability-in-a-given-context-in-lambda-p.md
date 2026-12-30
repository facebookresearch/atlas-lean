# Typability of pure terms in a given context of λP is undecidable

**System.** Use Dowek's λΠ-calculus (λP), with sorts $\mathit{Type}$ and $\mathit{Kind}$, the axiom $\mathit{Type}:\mathit{Kind}$, and products $\Pi x:U.\,V$ of sort $s$ when $U:\mathit{Type}$ and $V:s$ under $x:U$, for $s\in\{\mathit{Type},\mathit{Kind}\}$. This presentation includes abstractions over objects whose bodies are type expressions. Write $U\to V$ for a product whose bound variable does not occur free in $V$, and $\equiv_\beta$ for β-convertibility.

**Typability.** An object in a well-formed context $K$ is a term $t$ with $K\vdash t:U$ and $K\vdash U:\mathit{Type}$ for some $U$. A pure term has grammar $u ::= x\mid(u\,u)\mid\lambda x.u$, where $x$ ranges over variables. The content $|t|$ of an object leaves variables unchanged, erases annotations on abstractions, and acts recursively on application and abstraction bodies. A pure term $u$ is typable in $\Gamma$ if $u=|t|$ up to renaming bound variables for some object $t$ in a well-formed extension $\Gamma\Delta$. The extension adds fresh declarations; it does not change any declaration in $\Gamma$.

**Theorem.** There is no algorithm that, given a well-formed λP context $\Gamma$ and a pure term $u$, decides whether $u$ is typable in $\Gamma$. In fact, the problem remains undecidable with the context fixed to

$$
\Gamma_0=[T:\mathit{Type};\ a,b:T\to T;\ c,d:T;\ P:T\to\mathit{Type};\ F:\Pi x:T.\,((P\,x)\to T)],
$$

where all declared names are distinct and grouped declarations abbreviate consecutive entries.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [β-reduction](../../untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Huet's word encoding detects Post correspondence](huet-word-encoding-for-post-correspondence.md)
- [Repeated application forces a product telescope](repeated-application-forces-product-telescope.md)
- [A head symbol not bound at the top survives normalized application](head-symbol-under-normalized-application.md)
- [The identity test forces an iteration normal form](iteration-normal-form-from-identity-test.md)
- [Strong normalization of λP](strong-normalization-of-lambda-p.md)

## Proof

Take a binary Post correspondence instance $(\varphi_i,\psi_i)_{i=1}^n$ with $n\ge 1$. A solution is a nonempty sequence $i_1,\ldots,i_p$ of indices in $\{1,\ldots,n\}$ for which $\varphi_{i_1}\cdots\varphi_{i_p}=\psi_{i_1}\cdots\psi_{i_p}$. It suffices to reduce from nonempty instances, since the empty instance is an immediate no-instance. Put $S=T\to T$. Use Huet's encoding $\widehat w:S$ of a word $w$, with content $\widetilde w=|\widehat w|$. Let $\vec a$, $\vec I_0$, and $\vec D_0$ denote lists of $n$ copies of $a$, $\lambda y.y$, and $\lambda y.d$, respectively. Write $\widetilde{\boldsymbol\varphi}=(\widetilde\varphi_1,\ldots,\widetilde\varphi_n)$ and likewise $\widetilde{\boldsymbol\psi}$. A list in argument position stands for successive left-associated applications, not a tuple term. Form the pure term

$$
\lambda f.\lambda g.\lambda h.\,f\,(g\,\vec a)\,(h\,(g\,\widetilde{\boldsymbol\varphi}))\,(h\,(g\,\widetilde{\boldsymbol\psi}))\,(F\,c\,(g\,\vec I_0))\,(F\,d\,(g\,\vec D_0)).
$$

**From a decoration to a solution.** Suppose the term has an object decoration in $\Gamma_0\Delta$. Let $K$ be the context just before the binder for $g$, so $K$ consists of $\Gamma_0\Delta$ and the declaration for $f$. The object subterm $g\,\vec a$ forces the type of $g$ to be convertible to $\Pi x_1:S.\,\cdots\Pi x_n:S.\,B$, where $B$ is a β-normal type of sort $\mathit{Type}$ under $K,x_1:S,\ldots,x_n:S$. Let $Q=\lambda x_1:S.\,\cdots\lambda x_n:S.\,B$. Every other displayed argument to $g$ then has type convertible to $S$. In the word decorations this forces the outer annotation to be convertible to $T$; each inner abstraction in Huet's recursive encoding is applied to a variable of type convertible to $T$, so its annotation is forced as well.

Write $\widehat{\boldsymbol\varphi}$ and $\widehat{\boldsymbol\psi}$ for the lists of encoded words, and $\vec I$ and $\vec D$ for the $n$-fold repetitions of $I=\lambda y:T.\,y$ and $D=\lambda y:T.\,d$. The two uses of the same $h$ force $Q\,\widehat{\boldsymbol\varphi}\equiv_\beta Q\,\widehat{\boldsymbol\psi}$, since both argument types must convert to its one domain. The domain of $F\,c$ forces $Q\,\vec I\equiv_\beta P\,c$, and that of $F\,d$ forces $Q\,\vec D\equiv_\beta P\,d$.

The head of $Q$ cannot be one of its top variables $x_j$: such a variable has type $S$ unapplied and type $T$ with one argument, neither of which is convertible to $\mathit{Type}$. Since the β-normal form of $Q\,\vec I$ has head $P$, head preservation gives $B=P\,q$ for some normal $q:T$. Put $\delta=\lambda x_1:S.\,\cdots\lambda x_n:S.\,q$. Two applications headed by $P$ are β-convertible only if their arguments are, as is seen by normalizing the arguments. Thus

$$
\delta\,\widehat{\boldsymbol\varphi}\equiv_\beta\delta\,\widehat{\boldsymbol\psi},\qquad
\delta\,\vec I\equiv_\beta c,\qquad
\delta\,\vec D\equiv_\beta d.
$$

The identity test forces $q=x_{i_1}(\cdots(x_{i_p}\,c)\cdots)$ for some sequence of indices, with $q=c$ when $p=0$. The constant test excludes $p=0$, because $c$ and $d$ are distinct normal variables. The word test becomes the conversion in Huet's lemma for these indices, which gives a Post correspondence solution. This argument works in the extended context $K$; it does not assume the decoration can be typed in $\Gamma_0$ alone.

**From a solution to a decoration.** Given a solution $i_1,\ldots,i_p$, put $q=x_{i_1}(\cdots(x_{i_p}\,c)\cdots)$ and $W=\widehat\varphi_{i_1}(\cdots(\widehat\varphi_{i_p}\,c)\cdots)$. Write $a^p(c)$ for $p$ successive applications of $a$ to $c$. In $\Gamma_0$, use the annotations

$$
\begin{aligned}
f&:P\,(a^p(c))\to T\to T\to T\to T\to T,\\
g&:\Pi x_1:S.\,\cdots\Pi x_n:S.\,(P\,q),\\
h&:P\,W\to T.
\end{aligned}
$$

Annotate every remaining binder with $T$. The first argument to $f$ has type $P\,(a^p(c))$. The two inner arguments to $h$ have convertible types by the word-encoding lemma. Replacing all $x_j$ by $I$ sends $q$ to $c$; replacing them by $D$ sends $q$ to $d$ because $p>0$. The two $F$ applications therefore type-check and, like the two $h$ applications, have type $T$. The resulting term is an object in $\Gamma_0$ with the required content. The construction of the pure term is effective and $\Gamma_0$ is independent of the instance, so undecidability follows.

## Remarks

The empty-context problem is decidable: its typable pure terms are exactly the [simply typable terms](curry-style-lambda-p-types-exactly-the-simply.md). This does not contradict the fixed-context theorem: an empty context imposes no preassigned types on free variables. [Type checking in Curry-style λP](type-checking-in-curry-style-lambda-p-is.md) instead asks for a decoration at a prescribed type.

## Sources

- Gilles Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, LNCS 664, pp. 139–145, <https://doi.org/10.1007/BFb0037103>. In the [author's version](https://arxiv.org/pdf/2306.07599v1), §1, pp. 2–3 gives the calculus and normal-form facts; §2, p. 3 gives Definitions 1–3 and Proposition 2; §3, p. 4 gives the Post problem and its undecidability; §4, pp. 4–6 gives the fixed context and Theorem 2 with its reduction.
