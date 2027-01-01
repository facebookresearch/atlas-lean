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

- [TOT is Π⁰₂-complete and FIN is Σ⁰₂-complete](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/tot-is-pi02-complete-and-fin-is-sigma02-complete.md)
- [From finitely many halting inputs to non-proliferation](finite-halting-to-non-proliferation.md)

## Expansion

The missing step is a total computable map from each index $e$ of a partial computable function $\varphi_e$ on $\mathbb N$ to a [deterministic single-tape machine](finite-halting-to-non-proliferation.md) $M_e$ with a right-infinite tape over $0$, $1$ and blank, whose head stays put on a left move at the first cell. Use the computable bijection $b$ from $\mathbb N$ to all binary words in order of length and then lexicographically with $0$ before $1$, so $b(0)$ is the empty word. For every $e$ and $n$ in $\mathbb N$, require $M_e$ to halt on $b(n)$ if and only if $\varphi_e(n)$ is defined. Both acceptance and rejection count as halting.

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, [*Finite Groundings for ASP with Functions: A Journey through Consistency*](https://www.ijcai.org/proceedings/2024/0375.pdf), IJCAI 2024, §2 (p. 3387) and §4, Definition 4, and §4.1, Lemma 4 and the paragraph immediately following it (p. 3389).
