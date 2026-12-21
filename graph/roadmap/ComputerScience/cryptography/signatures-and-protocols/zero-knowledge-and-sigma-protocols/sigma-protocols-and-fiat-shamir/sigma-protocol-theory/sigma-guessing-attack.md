# Generic guessing impersonation against Sigma protocols

For each $n\in\mathbb{N}$ let $\Pi_n$ be a Sigma protocol with finite nonempty sets of
prover coins and challenges, and write $C_n$ for its challenge set. Assume perfect
special honest-verifier zero knowledge with a simulator $S_n$. For each statement
$x$ and challenge $e$, every commitment-response pair that $S_n(x,e)$ can return
must be accepted for $x$ and $e$, even if $x$ has no witness.

Given $x$, the guessing impersonator samples $e$ uniformly from $C_n$, draws a
commitment and response from $S_n(x,e)$, and sends that commitment. It gives the
same response on every verifier challenge. Its success probability against any
$x$ is at least $1/|C_n|$. In the direct-attack game a key generator produces a
statement and witness, only the statement is revealed to the impersonator, and
advantage is the probability of verifier acceptance. The same lower bound holds
for any such key generator.

A nonnegative function is negligible if for every natural number $j$ it is
bounded above by $n^{-j}$ for all sufficiently large $n$. Fix any class of
admissible impersonator families that contains the guessing family. If every
family in the class has negligible advantage, then $n\mapsto 1/|C_n|$ is negligible.

For $k(n)$ parallel copies of $\Pi_n$, sampled independently, the verifier uses
a uniform challenge tuple in $C_n^{k(n)}$ and requires acceptance in every
coordinate. For any function $k:\mathbb{N}\to\mathbb{N}$, the corresponding
coordinatewise guessing family has advantage at least $1/|C_n|^{k(n)}$. If a
class of admissible families for these repetitions contains that guessing family
and every member has negligible advantage, then $n\mapsto 1/|C_n|^{k(n)}$ is negligible.
For $k(n)=0$ the challenge tuple is empty and acceptance is automatic.

There is no cost model. Admissibility can represent computational restrictions;
that the guessing family is admissible is an assumption, not an efficiency claim
proved here.

## Proof sketch

The guessed challenge matches the uniform verifier challenge with probability $1/|C_n|$, and then the simulated conversation is accepting.

## Expansion

Statement prerequisites:

- [A Sigma protocol](../../zero-knowledge-proofs/sigma-protocol.md)
- [Perfect special honest-verifier zero knowledge](../../zero-knowledge-proofs/special-hvzk.md)

## Sources

- C. P. Schnorr, "Efficient Signature Generation by Smart Cards", Journal of Cryptology 4, 1991, pp. 161–174.
- Thomas Attema, Ronald Cramer and Lisa Kohl, "A Compressed Σ-Protocol Theory for Lattices", Advances in Cryptology – CRYPTO 2021, Springer, 2021, Section 3.3.
- D. Boneh and V. Shoup, A Graduate Course in Applied Cryptography, v0.6 (January 2023), Attack Game 18.1 and Definition 18.2 (p. 720), Definition 19.5 (p. 774), Exercises 19.6–19.7 (pp. 810–811), https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf.
