# Hard-attention transformers cannot compute Parity or 2-Dyck

No fixed-depth unique-hard-attention transformer encoder can recognize the binary Parity language or the 2-Dyck balanced-parentheses language across all input lengths.

Let $\mathrm{PARITY} \subseteq \{0, 1\}^+$ be the language of binary strings with an **even** number of ones (Hahn's convention), and let $\mathrm{Dyck}_2$ be the language of well-nested strings over two bracket types $\{ (, ), [, ] \}$.

For every fixed depth $L \ge 1$, head count $H \ge 1$, model dimension $d \ge 1$ and choice of positional encodings, no hard-attention transformer in Hahn's model (ties going to the first maximizer) recognizes $\mathrm{PARITY}$ on $\{0, 1\}^n$ for all $n \ge 1$, and none recognizes $\mathrm{Dyck}_2$ (Hahn, Corollary 2). Odd parity is excluded as well, by complementing the acceptance bit.

The proof rests on Hahn's Theorem 1, a random-restriction induction on depth: for any $C \in (0, 1)$, there exists an integer $c \ge 1$ (independent of $n$, depending on $C$ and the fixed transformer) such that for all sufficiently large $n$ there is a partial assignment leaving at least $C n$ input positions free under which the transformer's output depends on at most $c$ inputs. Because $\mathrm{PARITY}$ depends on every unfixed input bit whenever at least $c + 1$ bits remain free, no such transformer can compute $\mathrm{PARITY}$.

## Depends on

- [Hahn's transformer](../transformer-recognizers/hahn-transformers/hahn-transformer.md)
- [Hahn's attention modes](../transformer-recognizers/hahn-transformers/hahn-attention.md)
- [Acceptance by Hahn's transformer](../transformer-recognizers/hahn-transformers/accepts.md)
- [Language of Hahn's transformer](../transformer-recognizers/hahn-transformers/language.md)

## Proof depends on

- [Attention weights of Hahn's models](../transformer-recognizers/hahn-transformers/weights.md)
- [Activations of Hahn's transformer](../transformer-recognizers/hahn-transformers/activations.md)

## Background

- [Parity is not in AC0](../../../../TheoryOfComputation/circuit-complexity/lower-bounds-for-restricted-circuits/lower-bounds-for-ac0-circuits/parity-not-in-ac0.md): classical circuit lower bound placing Parity outside AC0

## Sources

- M. Hahn, *Theoretical limitations of self-attention in neural sequence models*, Transactions of the Association for Computational Linguistics 8 (2020), 156–171, Theorem 1 and Corollary 2. <https://doi.org/10.1162/tacl_a_00306>
