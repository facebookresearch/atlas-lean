# Syntax and signatures of F-omega

In Gallier's presentation of $F_\omega$, start with a set of base kinds containing $\star$.
Kinds $K,L$ are generated from these by the function kind $K\to L$. Take two countably infinite
supplies of variables, one for types ($t$) and one for terms ($x$).

A kind signature assigns a kind to each type constant $a$. It must include a constant
$\Rightarrow$ of kind $\star\to(\star\to\star)$ and a constant $\Pi_K$ of kind
$(K\to\star)\to\star$ for each kind $K$. Raw types $A,B$ have the grammar

$$
A ::= t \mid a \mid \lambda t{:}K.\,A \mid A\,B .
$$

Write $A\Rightarrow B$ for $((\Rightarrow)\,A)\,B$. In particular, $\Pi_K$ takes a type
operator as its argument: $\forall t{:}K.\,A$ abbreviates $\Pi_K(\lambda t{:}K.\,A)$.

A term signature $\Theta$ assigns each term constant $c$ in a possibly empty set $\Sigma$ a
closed raw type $\Theta(c)$, one with no free type variables. Raw terms $M,N$ have the grammar

$$
M ::= x \mid c \mid M\,N \mid \lambda x{:}A.\,M \mid M[B] \mid \Lambda t{:}K.\,M .
$$

Here $M[B]$ applies a term to a type. Applications associate to the left. Each abstraction
binds the indicated variable in its body. Identify expressions up to renaming bound variables.
Substitution $E[D/v]$ replaces the free occurrences of variable $v$ in expression $E$ by $D$
of the same syntactic category as $v$, renaming binders first to avoid capture. Type substitution
in terms also acts on annotations and type arguments.

## Sources

- J. H. Gallier, "On Girard's 'candidats de réductibilité'", in P. Odifreddi (ed.), *Logic and Computer Science*, Academic Press, 1990, [author's copy of 13 November 2012](https://www.cis.upenn.edu/~jean/sngirard.pdf), §§12–13, Definitions 12.1–12.5, 13.1–13.2, 13.4 and 13.6 and the conventions on pp. 47–48.
