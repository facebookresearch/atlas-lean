# Pass

Read the next symbol for each source request and put its ID in that symbol's bucket.
Skip requests to exhausted sources; empty old blocks contribute no segment. Each nonempty
segment keeps encounter order. On genuine streams and their previous `levels` state, the
segments in character order are the next prefix blocks.
