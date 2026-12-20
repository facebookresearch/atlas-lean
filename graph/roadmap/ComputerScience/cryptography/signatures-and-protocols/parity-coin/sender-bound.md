# An opening strategy cannot force either side of a fair challenge

For an injective public map, fix a first message and a desired bit. Even if the sender chooses
the opening after seeing the challenge, at most one of the two challenges yields that desired
bit. For an honest opening exactly one does. This bounds the unconditional probability of
producing the desired bit, not the probability conditioned on the sender choosing to open.

## Sources

- Arora and Barak, 8 January 2007 draft, §10.4.4, p. 202, <https://theory.cs.princeton.edu/complexity/book.pdf>. Injectivity implements the source's binding argument, with selective abort distinguished from a successful outcome.
