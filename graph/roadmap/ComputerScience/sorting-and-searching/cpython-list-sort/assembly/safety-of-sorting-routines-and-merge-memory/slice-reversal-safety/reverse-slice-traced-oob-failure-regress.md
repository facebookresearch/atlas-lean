# Reverse Slice Traced oob failure regression

A past-the-end endpoint remains observable: the valid left read precedes
the rejected right read, whose recorded extent is the actual backing size.
