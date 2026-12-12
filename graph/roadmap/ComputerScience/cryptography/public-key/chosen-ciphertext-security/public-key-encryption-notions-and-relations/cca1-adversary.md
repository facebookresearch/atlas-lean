# Cca1 Adversary

A two-stage adversary specified by four fixed transcript-processing functions, with a
polynomial random tape and query budgets.
The challenge messages have the fixed length `length.eval n`; `getD` pads short outputs
with false and ignores bits past that length. Both stages retain the public key,
random tape, and complete transcript, and the second stage receives the challenge.
