# Σ⁰₂-completeness of non-proliferation for answer set programs

Use a standard effective coding of finite safe normal programs by natural numbers. Function symbols and constraints are allowed. Let $N$ consist of the codes of programs that have only finitely many finite answer sets, possibly none, with no bound imposed on the number of infinite answer sets.

Then $N$ is $\Sigma^0_2$-complete under computable many-one reductions: $N\in\Sigma^0_2$, and for every $A\subseteq\mathbb N$ in $\Sigma^0_2$ there is a total computable $f:\mathbb N\to\mathbb N$ mapping each $x$ to a program code with

$$
x\in A \quad\Longleftrightarrow\quad f(x)\in N.
$$

## Depends on

- [Answer sets of normal programs with function symbols](answer-sets-of-normal-programs.md)
- [Non-proliferation](../../is-non-proliferous.md)
- [The arithmetical class $\Sigma_n$](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Non-proliferation of answer set programs belongs to Σ⁰₂](non-proliferation-upper-bound.md)
- [Σ⁰₂-hardness of non-proliferation for frugal programs](non-proliferation-frugal-hardness.md)

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, [*Finite Groundings for ASP with Functions: A Journey through Consistency*](https://www.ijcai.org/proceedings/2024/0375.pdf), IJCAI 2024, §2 (p. 3387) and §4, Definition 4, and §4.1, Theorem 2 (p. 3389).
