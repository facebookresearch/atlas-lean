# Equational theories and convergent subterm theories

**Setting.** Let $\mathcal F$ be a signature with finitely many function symbols in total, each of some finite arity; the nullary symbols are the *constants*. Let $\mathcal X$ be a set of variables and $\mathcal N$ a set of names. The terms $T(\mathcal F, \mathcal X, \mathcal N)$ are the variables, the names and the applications $f(t_1, \dots, t_k)$ of a $k$-ary symbol $f \in \mathcal F$ to terms; a term is *name-free* if it contains no names. A *substitution* replaces finitely many variables by terms and fixes every name. An *equational theory* $E$ is a set of equations $u = v$ between terms. A term $s$ is a *proper subterm* of $t$ if some nonempty path of function arguments leads from $t$ to $s$. The *rewriting relation* $\to_E$ orients each equation $u = v$ of $E$ from left to right and applies it in any context: $t \to_E t'$ if $t'$ arises from $t$ by replacing one occurrence of a term $u\theta$ by $v\theta$, for an equation $u = v$ of $E$ and a substitution $\theta$, at the root or inside any argument of any function symbol.

**Definition.** $E$ is a *convergent subterm theory* if

1. $E$ is finite (possibly empty);
2. both sides of every equation of $E$ are name-free;
3. the right side of every equation is a proper subterm of its left side or a constant of $\mathcal F$; and
4. $\to_E$ is convergent on all terms, open or closed and with or without names: it is terminating, that is, there is no infinite sequence of rewriting steps, and confluent, that is, rewriting sequences from a common term can be joined.

## Remarks

The sources' claims beyond the statement above. Cortier and Kremer (§4.1.1) define the equality $=_E$ of an equational theory as the smallest equivalence relation on terms that contains $u\theta =_E v\theta$ for every equation $u = v$ of $E$ and every substitution $\theta$ and is closed under the function symbols; see [Least equational congruence](eq-modulo-is-least.md). For a convergent subterm theory Abadi and Cortier state: "As usual, if $R$ is convergent then for all terms $U$ and $V$ we have $U =_E V$ if and only if $U{\downarrow} = V{\downarrow}$, where $U{\downarrow}$ and $V{\downarrow}$ are the normal forms of $U$ and $V$" (Abadi–Cortier, §4.1, after Definition 1); see [Equality by normal forms](eq-modulo-iff-normal-form-eq.md). Their Definition 1 speaks of "a finite set of equations $\bigcup_{i=1}^n \{M_i = N_i\}$ where $\mathrm{fn}(M_i) = \mathrm{fn}(N_i) = \emptyset$" and of the rewriting system $R = \bigcup_{i=1}^n \{M_i \to N_i\}$ being convergent. As examples of "destructor-constructor rules" that may be expressed in subterm theories, "typically convergent ones", it lists $\mathrm{fst}(\langle x, y\rangle) = x$, $\mathrm{snd}(\langle x, y\rangle) = y$ and $\mathrm{dec}(\mathrm{enc}(x, y), y) = x$ (§4.2).

## Sources

- V. Cortier and S. Kremer, "Formal models and techniques for analyzing security protocols: a tutorial", *Foundations and Trends in Programming Languages* 1(3), 2014, doi:10.1561/2500000001, copy at <https://inria.hal.science/hal-01090874>: Section 4.1.1 (equational theories).
- M. Abadi and V. Cortier, "Deciding knowledge in security protocols under equational theories", *Theoretical Computer Science* 367(1–2), 2006; preprint of 18 October 2005 at <https://members.loria.fr/VCortier/files/Papers/AbadiCortierTCS06.pdf>: Section 4.1, Definition 1 (convergent subterm theories), and Section 4.2 (examples).
