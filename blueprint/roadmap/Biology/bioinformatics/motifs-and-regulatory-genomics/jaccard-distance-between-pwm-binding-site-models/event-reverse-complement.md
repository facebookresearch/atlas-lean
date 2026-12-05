# Event reverse Complement

Reading the window backwards and complementing each letter realizes the reverse-complement
matrix on threshold events: column `j` reads position `w - 1 - j`, a reflection about the
window center. At width zero there are no positions to read.
