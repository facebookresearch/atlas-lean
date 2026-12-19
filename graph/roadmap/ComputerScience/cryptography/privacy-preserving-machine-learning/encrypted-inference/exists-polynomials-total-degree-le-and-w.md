# Polynomial semantics of CryptoNets

Each coordinate of a finite network is an
integer multivariate polynomial of total degree at most `2^L`, where `L` is the number
of square layers. Every square-free network, including any consecutive square-free
block of a larger network, has one integer weighted-sum representation valid for all
inputs; replacing the block preserves the larger network's output. Layer dimensions and
pooling windows are finite; weights and biases are public
integer data independent of the input. The layer syntax and evaluation permit products
of two input-dependent values only at square activations.

The total-degree bound in terms of the number of square layers is derived here for the
integer model. For the layer operations and the collapse of consecutive affine layers, see
R. Gilad-Bachrach et al., *CryptoNets: Applying Neural Networks to Encrypted Data with High
Throughput and Accuracy*, ICML 2016, PMLR 48, §2 and §§3.2.1–3.2.5,
https://proceedings.mlr.press/v48/gilad-bachrach16.html.
The earlier polynomial-approximation approach is P. Xie et al., *Crypto-Nets: Neural
Networks over Encrypted Data*, arXiv:1412.6181 (2014).
