# Insert

Insert `key`: return `none` if `key` is already live. Otherwise write it into the first
free or tombstone slot of its probe sequence and return the updated table, or return `none` if
no such slot exists. The caller's input table is not modified.
