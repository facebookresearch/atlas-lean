# Simulating multi-pre-norm with projected pre-norm

Proposition 1 concerns replacing one multi-pre-norm layer with $k$ blocks
by $k+1$ projected pre-norm layers. Here $k\ge 1$ divides the hidden
dimension. The simulation needed for decoding must preserve the output
at the precision fixed for the run.

## Expansion

1. Specify how the residual stream stores each normalized projection and
   how the final layer reads their concatenation. Account for the extra
   coordinates and the domain of every normalization.
2. Check the rescaling by $\sqrt{k}$ in Appendix A.1, including any
   padding used for representability. Establish that the rounded computation
   preserves the comparisons and token choices in each lower bound.

## Depends on

- [Multi-pre-norm](multi-pre-norm.md)
- [Projected pre-norm](projected-pre-norm.md)
- [Layer normalization to a centered unit vector](centered-unit-layer-norm.md)
- [Log-precision decoding with intermediate tokens](chain-of-thought-recognition.md)

## Proof depends on

- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §2.1, p. 5, and Appendix A.1, Definitions 4 and 5 and proof of Proposition 1, pp. 11 and 12.
