# Σ⁰₂-hardness of non-proliferation for frugal programs

Deciding non-proliferation is $\Sigma^0_2$-hard under computable many-one reductions even with the promise of frugality.

More precisely, for every $A\subseteq\mathbb N$ in the arithmetical class $\Sigma^0_2$ there is a total computable map sending each $x\in\mathbb N$ to a finite safe normal program $P_x$ with function symbols and constraints allowed. For every $x$, all answer sets of $P_x$ are finite, and

$$
x\in A \quad\Longleftrightarrow\quad P_x \text{ has only finitely many finite answer sets}.
$$

The finite count includes zero.

## Depends on

- [Answer sets of normal programs with function symbols](answer-sets-of-normal-programs.md)
- [Non-proliferation](../../is-non-proliferous.md)
- [Frugality](../../is-frugal.md)
- [The arithmetical class $\Sigma_n$](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [TOT is Π⁰₂-complete and FIN is Σ⁰₂-complete](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/totality-and-finiteness-index-sets-are-complete.md)
- [From finitely many halting inputs to non-proliferation](finite-halting-to-non-proliferation.md)

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, [*Finite Groundings for ASP with Functions: A Journey through Consistency*](https://www.ijcai.org/proceedings/2024/0375.pdf), IJCAI 2024, §2 (p. 3387) and §4, Definition 4, and §4.1, Lemma 4 and the paragraph immediately following it (p. 3389).
