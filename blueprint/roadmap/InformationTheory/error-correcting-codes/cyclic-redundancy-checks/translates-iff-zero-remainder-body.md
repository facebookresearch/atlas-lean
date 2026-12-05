# Acceptance characterization, restart-aware

The parser
translates a token list to an output exactly when the token list ends
in one complete frame whose body has length `l + r` and zero CRC
remainder, after an arbitrary prefix. Acceptance and output are
decided separately:
- acceptance depends on the final frame alone: its `start` restarts
  the parser from whatever state the prefix left, so the prefix may
  hold frames that were rejected or cut short;
- the output is everything emitted while reading the prefix, bits of
  such frames included, followed by the first `l` bits of the final
  body.

A single complete frame is the empty-prefix case. The output is the
sequence of payloads when the prefix is a concatenation of clean
frames, as in `twoConsecutiveFrames_translate`.
