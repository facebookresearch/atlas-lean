# Absolute traffic bounds each counter

Starting from zero, the magnitude of any counter is bounded by the sum of the magnitudes
of the increments. Applied at each prefix this gives a safe signed capacity despite later
cancellation. For unit updates this sum is just stream length.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, p. 76; the source gives logarithmic counter space for unit updates. This bound uses absolute traffic for general increments.
