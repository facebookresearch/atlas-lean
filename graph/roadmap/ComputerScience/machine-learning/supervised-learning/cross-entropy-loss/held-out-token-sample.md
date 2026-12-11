# Held Out Token Sample

Return the ordered pairs of preceding prefix and target token. For a stream, pair every token
with its stream prefix and append nothing. For a list of sentences whose tokens exclude the stop
symbol, append one stop to each sentence, form the pairs starting from an empty prefix each time,
and concatenate the lists in sentence order.
