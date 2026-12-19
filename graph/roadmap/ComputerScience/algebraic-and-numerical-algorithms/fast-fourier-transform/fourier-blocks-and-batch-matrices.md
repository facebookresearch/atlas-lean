# Fourier blocks and batch matrices

Use the admissible fields and transforms of [admissible fields and the Fourier transforms of a finite abelian group](admissible-fields-and-finite-abelian-fourier-transforms.md). Let $K$ be a field and $n$ a natural.

**Definition.** A *Fourier block* of order $n$ over $K$ consists of a finite abelian group $G$ for which $K$ is admissible, bijections $p:\{0,\dots,n-1\}\to G$ and $q:\{0,\dots,n-1\}\to\widehat G$, and a direction, forward or inverse. Its matrix is the $n\times n$ matrix with entry $q(i)(p(j))$ in row $i$ and column $j$ for the forward direction, and $n^{-1}q(j)(-p(i))$ for the inverse direction. For Fourier blocks $F_1,\dots,F_J$ of order $n$ over $K$, the *batch matrix* is the $Jn\times Jn$ block-diagonal matrix whose $j$-th diagonal block is the matrix of $F_j$ and whose other entries are zero.

The groups and the directions may differ from block to block, while all blocks share the field $K$.

## Depends on

- [Admissible fields and the Fourier transforms of a finite abelian group](admissible-fields-and-finite-abelian-fourier-transforms.md)

## Proof depends on

None.

## Sources

- OpenAI, [Fourier blocks, their matrices and batch matrices](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L250-L273), among the definitions of the [pinned statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L294-L311) of `batchedFourierComplexity`.
