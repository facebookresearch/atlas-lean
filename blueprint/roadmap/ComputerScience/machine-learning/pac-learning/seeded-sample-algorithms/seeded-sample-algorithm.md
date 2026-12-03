# Sample algorithm with a shared seed

On measurable spaces `X`, `Ω`, and `Y`, an
`m`-sample algorithm consists of a probability law on seeds and a Markov kernel giving an
output law on `Y` for every seed and every sample `Fin m → X`. For `m = 0` the sample is empty.
This is the model of Impagliazzo, Lei, Pitassi, and Sorrell, *Reproducibility in Learning*
(STOC 2022), Definition 1.1, with a kernel allowing additional private randomness.
