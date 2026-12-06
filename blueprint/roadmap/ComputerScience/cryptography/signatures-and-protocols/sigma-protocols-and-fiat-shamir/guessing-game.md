# Guessing Game

The guessing impersonator fixes `c` before the verifier's challenge, samples an independent
uniform response `z`, sends the commitment of `simTranscript g y (c, z)`, and answers with `z`.
The verifier samples its challenge uniformly from the nonempty finite set `C`.
