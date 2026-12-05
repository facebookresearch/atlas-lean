# Stopping a next-token language model

A predictor for the next word need not give a probability distribution on completed sentences. First distinguish *reaching* a prefix from *stopping* at it. Then account for the mass of strings still growing at a finite horizon. A uniform chance of stopping prevents any mass from escaping to infinite strings.

- [Prefix and completed-string weights](prefix-and-completed-string-weights.md)
- [Stopped and surviving mass at a token horizon](stopped-and-surviving-mass.md)
- [A uniform stopping chance gives a law on finite strings](uniform-stopping-implies-tightness.md)
