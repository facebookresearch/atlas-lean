# One-way puzzles against classical-advice adversaries

**One-way puzzles against classical-advice adversaries**, specified as a predicate on
sampler/verifier pairs: a quantum polynomial-time sampler on `1^n` produces classical puzzle/key
pairs, honest verification fails with negligible probability, and every non-uniform polynomial-size
quantum adversary family indexed by `n` produces an accepted key from the puzzle with negligible
probability. Verification is an arbitrary Boolean predicate with no efficiency requirement. This
records the definition without asserting existence of one-way puzzles.

The sampler uses the repository's uniform `BQP` circuit presentation:
polynomially many zero ancillas and rational-entry 2-local unitary gates,
with polynomial-time classical gate generation and output post-processing.
Adversaries use the corresponding polynomial-advice presentation of
non-uniform circuits: arbitrary polynomially bounded classical advice may
encode each parameter's circuit, including its classical post-processing.
The uniform interpreter bounds gate-description generation and classical
post-processing as well as gate count and qubit count. This permits
non-uniform families, rather than only uniform adversaries. The adversary
input frames `(1^n, s)` and the advice, so the adversary's resources are
measured in `n`, the puzzle length and the advice length; no declaration here
bounds the length of sampled puzzles. The
rational-entry circuit model is the repository's presentation convention.

Both probabilities use normalized Born weights. Negligibility is Mathlib's
`SuperpolynomialDecay` in the natural security parameter; overwhelming
correctness means negligible honest failure. This is the classical-output
quantum relaxation of one-way functions with a quantum sampler.

Khurana and Tomer's adversaries also receive polynomial-size quantum advice
states (arXiv:2310.11526v4, Definition 3.2 and Section 3.1), and their verifier
is an algorithm halting on every input; here the advice is classical and the
verifier is any Boolean function.

## Sources

- Dakshita Khurana and Kabir Tomer, "Commitments from Quantum One-Wayness", STOC 2024, https://arxiv.org/abs/2310.11526.
