# Merge Data Memmove overlap snapshot regression

A rightward overlapping merge move reads every entry from the pre-move
snapshot; an increasing-address implementation would not produce this array.
