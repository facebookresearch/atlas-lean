# Cca1 Adversary

A uniform, two-stage adversary with a polynomial random tape and query budgets.
The challenge messages have the fixed length `length.eval n`; `getD` pads short outputs
with false and ignores bits past that length. Both stages retain the public key,
random tape, and complete transcript, and the second stage receives the challenge.
