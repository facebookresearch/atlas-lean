# Polynomial neural networks for homomorphic inference

A *polynomial network* in the sense of CryptoNets is a feed-forward network whose layers are weighted sums with public integer weights and biases, the square activation $z\mapsto z^2$, and scaled mean pooling (window sums without division).

Inputs and weights are fixed-precision reals scaled to integers. The layers are:

- *weighted sum* $z\mapsto Wz+b$ (convolution or fully connected) with integer $W$ and $b$ known in the clear to the evaluator;
- *square activation*, $z_j\mapsto z_j^2$ coordinatewise, in place of sigmoid or rectified linear activations;
- *scaled mean pooling*, $z\mapsto\sum_{j\in S}z_j$ over each pooling window $S$, in place of max pooling.

Consecutive layers with no square activation between them may be collapsed into one weighted sum. CryptoNets evaluates such networks under homomorphic encryption, with the weights as plaintexts; the source recommends taking these replacements into account during training.

## Remarks

**The source's version.** On degree, CryptoNets says of the encryption scheme that "this cryptosystem allows to compute polynomial functions of a fixed maximal degree on the encrypted data" (Section 1), and of the network that "Since homomorphic encryption supports only additions and multiplications, only polynomial functions can be computed in a straightforward way" (Section 2); its activation is "the lowest-degree non-linear polynomial function, which is the square function" (Section 2). Of the weighted sums, it says that "the multiplications here are between precomputed weights and the values of the feeding layer" (Section 2).

## Depends on

None.

## Proof depends on

None.

## Expansion

Exact encrypted evaluation (plaintext range, noise, CRT over several plaintext moduli, slot batching) is treated in CryptoNets, Section 3.

## Sources

- Ran Gilad-Bachrach, Nathan Dowlin, Kim Laine, Kristin Lauter, Michael Naehrig, John Wernsing, "CryptoNets: Applying Neural Networks to Encrypted Data with High Throughput and Accuracy", ICML 2016, PMLR 48, §2 and §§3.2.1–3.2.5, [PMLR copy](https://proceedings.mlr.press/v48/gilad-bachrach16.html).
- Pengtao Xie, Misha Bilenko, Tom Finley, Ran Gilad-Bachrach, Kristin Lauter, Michael Naehrig, "Crypto-Nets: Neural Networks over Encrypted Data", arXiv:1412.6181 (2014), the earlier approach that replaces activations by approximating polynomials.
